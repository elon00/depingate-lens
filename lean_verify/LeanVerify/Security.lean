import LeanVerify.Invariants
namespace LeanVerify
theorem depingate_lens_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : depingate_lensMint st amt val = none := by
  simp [depingate_lensMint, hLock]

theorem depingate_lens_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * depingate_lensUnitCostWei) : depingate_lensMint st amt val = none := by
  unfold depingate_lensMint
  simp [Nat.not_le_of_lt hUnder]

theorem depingate_lens_zero_owner_rejected (st : ContractState) :
    depingate_lensAcceptOwner st 0 = none := by
  simp [depingate_lensAcceptOwner]
end LeanVerify
