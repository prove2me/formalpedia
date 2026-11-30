-- Prove2me | Theorems.hex_cf.hex_57.Thm_Auto_aux_leftBumpOne_leftBumpOne_local_finset_bound
-- name    : Auto.aux_leftBumpOne_leftBumpOne_local_finset_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:14:12.720578+00:00
-- url     : https://prove2.me/theorems/cf578549-3915-451f-8c07-56c20471279c
-- title:
--   Auto: aux left Bump One left Bump One local finset bound
-- statement:
--   The Auto construction uses the aux left Bump One left Bump One local finset bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10445-L10595
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10445-L10595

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

theorem Auto.aux_leftBumpOne_leftBumpOne_local_finset_bound {n : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n) (k : ℤ)
    (hk : k ≤ -1) (J : ℕ) (hJ : 0 < J)
    (κ : Finset ℤ) (hcard : κ.card ≤ J + 1) :
    ∑ ell ∈ κ,
      (finiteVariationSeminorm
        (fun s : aux_dyadicInterval ell ↦
          aux_leftBumpOne_averageLp hn (phiFourSchwartz b k) f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
      16 * ENNReal.ofReal
        (Real.sqrt (C_leftBumpOneShortOne n) *
          Real.sqrt (C_leftBumpOneShortTwo n) * Real.rpow 2 ((k : ℝ) / 2)) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by sorry
