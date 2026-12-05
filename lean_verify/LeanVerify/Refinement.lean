import LeanVerify.Correctness
namespace LeanVerify
def depingate_lensInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (depingate_lensMint depingate_lensInit 2 (2 * depingate_lensUnitCostWei)).isSome = true := by decide
example : depingate_lensMint { depingate_lensInit with locked := 2 } 1 depingate_lensUnitCostWei = none := by decide
example : depingate_lensAcceptOwner depingate_lensInit 0 = none := by decide
end LeanVerify
