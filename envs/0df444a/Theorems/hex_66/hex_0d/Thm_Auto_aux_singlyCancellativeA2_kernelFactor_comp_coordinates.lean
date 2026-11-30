-- Prove2me | Theorems.hex_66.hex_0d.Thm_Auto_aux_singlyCancellativeA2_kernelFactor_comp_coordinates
-- name    : Auto.aux_singlyCancellativeA2_kernelFactor_comp_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:29:22.298141+00:00
-- url     : https://prove2.me/theorems/660d9a1f-a18b-5eba-98d9-98d540b5397c
-- title:
--   Auto: aux singly Cancellative A2 kernel Factor comp coordinates
-- statement:
--   Auxiliary pointwise identification of the source and target kernel factors in
--   Proposition `Auto.singlyCancellativeKernel_memW0`.  It is used by
--   `aux_singlyCancellativeA2_raw_coordinate_identity` in the proof of
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5379-L5410
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5379-L5410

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

theorem Auto.aux_singlyCancellativeA2_kernelFactor_comp_coordinates (k d : ℕ)
    (rho : KKernel k) (phi : ℝ → ℝ)
    (p : aux_singlyCancellativeA2GroupedSource k d) :
    aux_singlyCancellativeA2TargetKernelFactor k d rho phi
      (aux_singlyCancellativeA2CoordinatesGrouped k d p) =
        aux_singlyCancellativeA2SourceKernelFactor k d rho phi p := by sorry
