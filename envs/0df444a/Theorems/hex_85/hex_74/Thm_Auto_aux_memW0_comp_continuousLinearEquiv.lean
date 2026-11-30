-- Prove2me | Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
-- name    : Auto.aux_memW0_comp_continuousLinearEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:35:26.439154+00:00
-- url     : https://prove2.me/theorems/85749579-89b1-5600-8051-f358afdd8bbb
-- title:
--   Auto: aux mem W0 comp continuous Linear Equiv
-- statement:
--   Auxiliary invertible-linear part of the finite-dimensional affine changes of variables used in
--   the cube and prism estimates.  The result packages the radius comparison required by `MemW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L529-L538
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L529-L538

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_memW0_comp_continuousLinearEquiv {E F K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ProperSpace F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
    [NormedAddCommGroup K] {f : F → K} (hf : MemW0 f) (e : E ≃L[ℝ] F) :
    MemW0 (f ∘ e) := by sorry
