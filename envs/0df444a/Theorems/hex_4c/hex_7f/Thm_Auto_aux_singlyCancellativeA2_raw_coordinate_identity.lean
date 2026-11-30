-- Prove2me | Theorems.hex_4c.hex_7f.Thm_Auto_aux_singlyCancellativeA2_raw_coordinate_identity
-- name    : Auto.aux_singlyCancellativeA2_raw_coordinate_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:23:34.782785+00:00
-- url     : https://prove2.me/theorems/4c7f766e-748c-4337-ad53-2db9a12f3a26
-- title:
--   Auto: aux singly Cancellative A2 raw coordinate identity
-- statement:
--   Auxiliary raw A² coordinate identity in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  It transports the two-fibre
--   source integrand to the unintegrated lifted prism integrand, and is used in
--   the proof of `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5418-L5442
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5418-L5442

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

theorem Auto.aux_singlyCancellativeA2_raw_coordinate_identity (k d : ℕ) (hk : 1 ≤ k)
    (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + d) → RealVector (k + 1 + d) → ℝ) :
    (∫ p : aux_singlyCancellativeA2GroupedSource k d,
      aux_singlyCancellativeA2SourceKernelFactor k d rho phi p *
        aux_singlyCancellativeA2SourceCornerProduct k d hk F p) =
      ∫ z : aux_singlyCancellativeA2Target k d,
        aux_singlyCancellativeA2TargetKernelFactor k d rho phi z *
          aux_singlyCancellativeA2TargetCornerProduct k d F z := by sorry
