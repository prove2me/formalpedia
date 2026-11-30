-- Prove2me | Theorems.hex_64.hex_8c.Thm_Auto_aux_leftBumpOne_local_variation_product
-- name    : Auto.aux_leftBumpOne_local_variation_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:12:42.003135+00:00
-- url     : https://prove2.me/theorems/648c4a8a-c52b-519c-95a6-58675f91fcf0
-- title:
--   Auto: aux left Bump One local variation product
-- statement:
--   The Auto construction uses the aux left Bump One local variation product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10013-L10109
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L10013-L10109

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

theorem Auto.aux_leftBumpOne_local_variation_product {n : ℕ} (hn : 2 ≤ n)
    (phi tau : SchwartzMap ℝ ℝ) (htau : (tau : ℝ → ℝ) = aux_tBump phi)
    (f : ReductionNormalizedTuple n) (J : ℕ) (k : ℤ) :
    (finiteVariationSeminorm
      (fun s : aux_dyadicInterval k ↦
        aux_leftBumpOne_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
      8 *
        (∫⁻ t in Set.Icc (1 : ℝ) 2,
          eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ phi q)
            (fun i y ↦ f.1 i y)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹) ^
          ((2 : ℝ)⁻¹) *
        (∫⁻ t in Set.Icc (1 : ℝ) 2,
          eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ tau q)
            (fun i y ↦ f.1 i y)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹) ^
          ((2 : ℝ)⁻¹) := by sorry
