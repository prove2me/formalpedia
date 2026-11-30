-- Prove2me | Theorems.hex_d3.hex_98.Thm_Auto_aux_leftBumpOneLong_tensor_whitney_prefix
-- name    : Auto.aux_leftBumpOneLong_tensor_whitney_prefix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:55.107034+00:00
-- url     : https://prove2.me/theorems/d3987f66-4e7b-5340-af0b-0947533def98
-- title:
--   Auto: aux left Bump One Long tensor whitney prefix
-- statement:
--   The Auto construction uses the aux left Bump One Long tensor whitney prefix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9129-L9226
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L9129-L9226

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

theorem Auto.aux_leftBumpOneLong_tensor_whitney_prefix {n : ℕ} (hn : 2 ≤ n)
    (a : ℤ → ℝ) (ha : SpacedSequence a) (psi : SchwartzMap ℝ ℝ)
    (c : ℝ) (hc : 0 < c) (Psi : WhitneyKernelData)
    (hkernel : Psi.kernel = fun v => c * tensorSquare psi v)
    (f : ReductionNormalizedTuple n) (J : ℕ) (hJ : 0 < J) :
    ∑ j : Fin J,
      eLpNorm (twistedAverageAtScale (a (j : ℤ)) (fun x => psi x)
        (fun i x => f.1 i x)) 2 volume ^ 2 ≤
      ENNReal.ofReal (c⁻¹ * C_inductPositiveTermsReductionWhitney n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by sorry
