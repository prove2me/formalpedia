-- Prove2me | Theorems.hex_9a.hex_9f.Thm_Auto_aux_shortLong_local_finset_bound
-- name    : Auto.aux_shortLong_local_finset_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:03:56.348159+00:00
-- url     : https://prove2.me/theorems/9a9fea5e-8aa8-5eff-aaa3-f7025897f05e
-- title:
--   Auto: aux short Long local finset bound
-- statement:
--   The Auto construction uses the aux short Long local finset bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1858-L1902
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L1858-L1902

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

theorem Auto.aux_shortLong_local_finset_bound {n : ℕ} (hn : 2 ≤ n)
    (phi : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n)
    (tau : SchwartzMap ℝ ℝ) (htau : (tau : ℝ → ℝ) = aux_tBump phi)
    (htauHyp : aux_mainAuxiliaryHypotheses tau)
    (J : ℕ) (hJ : 0 < J) (kappa : Finset ℤ) (hcard : kappa.card ≤ J + 1) :
    ∑ k ∈ kappa,
      (finiteVariationSeminorm
        (fun s : aux_dyadicInterval k ↦
          aux_shortLong_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
      2 * ENNReal.ofReal (C_mainAuxOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by sorry
