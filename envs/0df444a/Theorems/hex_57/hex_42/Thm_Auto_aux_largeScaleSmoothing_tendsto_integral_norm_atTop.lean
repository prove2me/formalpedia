-- Prove2me | Theorems.hex_57.hex_42.Thm_Auto_aux_largeScaleSmoothing_tendsto_integral_norm_atTop
-- name    : Auto.aux_largeScaleSmoothing_tendsto_integral_norm_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:54:52.758048+00:00
-- url     : https://prove2.me/theorems/57427478-b809-554f-af1b-017953fcde7a
-- title:
--   Auto: aux large Scale Smoothing tendsto integral norm at Top
-- statement:
--   Diagonal Fourier cancellation makes the large-scale smoothing integral vanish.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1078-L1144
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1078-L1144

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_largeScaleSmoothing_tendsto_integral_norm_atTop
    (M : RealPlane → ℝ) (hM : MemW0 M)
    (hcancel : ∀ ξ : ℝ, aux_fourierPlane M (ξ, -ξ) = 0) :
    Tendsto (fun t : ℝ => ∫ v : RealPlane, |aux_largeScaleSmoothing M t v|)
      atTop (nhds 0) := by sorry
