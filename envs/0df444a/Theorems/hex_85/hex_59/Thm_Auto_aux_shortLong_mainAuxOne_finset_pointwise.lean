-- Prove2me | Theorems.hex_85.hex_59.Thm_Auto_aux_shortLong_mainAuxOne_finset_pointwise
-- name    : Auto.aux_shortLong_mainAuxOne_finset_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:03:31.456139+00:00
-- url     : https://prove2.me/theorems/8559d5ed-45c5-56e1-9d9e-e6f9d4918a80
-- title:
--   Auto: aux short Long main Aux One finset pointwise
-- statement:
--   The Auto construction uses the aux short Long main Aux One finset pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1537-L1608
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1537-L1608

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

theorem Auto.aux_shortLong_mainAuxOne_finset_pointwise {n : ℕ} (hn : 2 ≤ n)
    (psi : SchwartzMap ℝ ℝ) (hpsi : aux_mainAuxiliaryHypotheses psi)
    (f : ReductionNormalizedTuple n) (J : ℕ) (hJ : 0 < J)
    (kappa : Finset ℤ) (hcard : kappa.card ≤ J + 1)
    (t : ℝ) (ht : t ∈ Set.Icc 1 2) :
    (∑ k ∈ kappa,
      eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun x ↦ psi x)
        (fun i x ↦ f.1 i x)) 2 volume ^ (2 : ℝ)) ≤
      2 * ENNReal.ofReal (C_mainAuxOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by sorry
