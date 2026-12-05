import LeanVerify.Transitions
namespace LeanVerify
def depingate_lensSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= depingate_lensMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
