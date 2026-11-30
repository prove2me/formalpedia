-- Prove2me | Theorems.hex_ac.hex_7c.Thm_Auto_aux_largeScaleSmoothing_tendsto_zero
-- name    : Auto.aux_largeScaleSmoothing_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:54:53.780159+00:00
-- url     : https://prove2.me/theorems/ac7c5c50-1af6-5ad5-9187-053919884bbe
-- title:
--   Auto: aux large Scale Smoothing tendsto zero
-- statement:
--   The cancellation estimate implies convergence of the smoothing in `L¹`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1147-L1172
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1147-L1172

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

theorem Auto.aux_largeScaleSmoothing_tendsto_zero
    (M : RealPlane → ℝ) (hM : MemW0 M)
    (hcancel : ∀ ξ : ℝ, aux_fourierPlane M (ξ, -ξ) = 0) :
    Tendsto (fun t : ℝ => eLpNorm (aux_largeScaleSmoothing M t) 1 volume)
      atTop (nhds 0) := by sorry
