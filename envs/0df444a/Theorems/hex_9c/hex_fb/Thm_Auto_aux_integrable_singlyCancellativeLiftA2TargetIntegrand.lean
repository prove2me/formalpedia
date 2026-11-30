-- Prove2me | Theorems.hex_9c.hex_fb.Thm_Auto_aux_integrable_singlyCancellativeLiftA2TargetIntegrand
-- name    : Auto.aux_integrable_singlyCancellativeLiftA2TargetIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:30:03.890917+00:00
-- url     : https://prove2.me/theorems/9cfbb7fa-9e56-5c82-a8dd-68453053324a
-- title:
--   Auto: aux integrable singly Cancellative Lift A2 Target Integrand
-- statement:
--   The A² target integrand is integrable.  This auxiliary fact supplies the
--   Fubini and measure-transport justification needed for Proposition
--   `Auto.singlyCancellativeKernel_memW0`, specifically for
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6434-L6490
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6434-L6490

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

theorem Auto.aux_integrable_singlyCancellativeLiftA2TargetIntegrand
    (k d : ℕ) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ) :
    Integrable (fun z : aux_singlyCancellativeA2Target k d =>
      aux_singlyCancellativeA2TargetKernelFactor k d rho phi z *
        aux_singlyCancellativeA2TargetCornerProduct k d (fun i x => F i x) z) := by sorry
