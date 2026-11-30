-- Prove2me | Theorems.hex_7c.hex_dd.Thm_Auto_aux_smoothing_G_high_scale_tail
-- name    : Auto.aux_smoothing_G_high_scale_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:35.357272+00:00
-- url     : https://prove2.me/theorems/7cdd5a9e-2899-4ad9-bfe9-67364b9e6c0a
-- title:
--   Auto: aux smoothing G high scale tail
-- statement:
--   The Auto construction uses the aux smoothing G high scale tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1750-L1759
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1750-L1759

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_smoothing_G_high_scale_tail (b : windowBasedBumpFunctions) :
    Tendsto (fun N : ℕ => eLpNorm
      (aux_realConvolution (aux_smoothing_G b)
        (aux_realRescaled ((2 : ℝ) ^ ((N + 1 : ℕ) : ℤ))
          (fun y ↦ b.phi0 y))) 2 volume) atTop (nhds 0) := by sorry
