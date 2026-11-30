-- Prove2me | Theorems.hex_54.hex_e1.Thm_Auto_aux_shortLong_finset_sum_as_dyadic_chain
-- name    : Auto.aux_shortLong_finset_sum_as_dyadic_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:03:26.606744+00:00
-- url     : https://prove2.me/theorems/54e12ef3-6c5a-509d-a5b9-d804fc6bafee
-- title:
--   Auto: aux short Long finset sum as dyadic chain
-- statement:
--   The Auto construction uses the aux short Long finset sum as dyadic chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1478-L1535
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1478-L1535

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_shortLong_finset_sum_as_dyadic_chain (kappa : Finset ℤ)
    (hkappa : kappa.Nonempty) :
    ∃ (K : ℕ) (_ : 0 < K) (_ : K = kappa.card) (q : aux_dyadicChain K),
      ∀ F : ℤ → ℝ≥0∞,
        (∑ k ∈ kappa, F k) = ∑ j : Fin K, F (q.1 j.castSucc) := by sorry
