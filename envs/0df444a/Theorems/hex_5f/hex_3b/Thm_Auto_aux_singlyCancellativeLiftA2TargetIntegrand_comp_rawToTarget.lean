-- Prove2me | Theorems.hex_5f.hex_3b.Thm_Auto_aux_singlyCancellativeLiftA2TargetIntegrand_comp_rawToTarget
-- name    : Auto.aux_singlyCancellativeLiftA2TargetIntegrand_comp_rawToTarget
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:34.506928+00:00
-- url     : https://prove2.me/theorems/5f3bc688-18ad-5cd4-b7e1-6aec6de00a53
-- title:
--   Auto: aux singly Cancellative Lift A2 Target Integrand comp raw To Target
-- statement:
--   Auxiliary pointwise identification of the raw lifted integrand with the A²
--   target integrand in Proposition `Auto.singlyCancellativeKernel_memW0`.
--   It is used to transport the lifted prism form in
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6369-L6426
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6369-L6426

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

theorem Auto.aux_singlyCancellativeLiftA2TargetIntegrand_comp_rawToTarget
    (k d : ℕ) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + d) → RealVector (k + 1 + d) → ℝ) :
    (fun z : aux_singlyCancellativeA2Target k d =>
      aux_singlyCancellativeA2TargetKernelFactor k d rho phi z *
        aux_singlyCancellativeA2TargetCornerProduct k d F z) ∘
        aux_singlyCancellativeLiftA2_rawToTarget k d =
      fun p : ((RealVector (k + 1) × ℝ) × ℝ) × RealVector (k + 1 + d) =>
        aux_singlyCancellativeLiftExpandedKernel k rho phi p.1 *
          ∏ h : Fin (k + 1) → Fin 2,
            ∏ i : Fin (k + 1 + d - (k + 1) + 1),
              F (prismIndex (show 1 ≤ k + 1 by omega) (by omega) i)
                (aux_prismPullback (k + 1 + d) (k + 1) (by omega)
                  h i p.1.1.1 p.1.1.2 p.2) := by sorry
