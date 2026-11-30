-- Prove2me | Theorems.hex_72.hex_11.Thm_Auto_aux_singlyCancellativeLift_prismForm_expand_A2Target
-- name    : Auto.aux_singlyCancellativeLift_prismForm_expand_A2Target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:18.189253+00:00
-- url     : https://prove2.me/theorems/721125b8-796f-5129-8625-f3001060376f
-- title:
--   Auto: aux singly Cancellative Lift prism Form expand A2 Target
-- statement:
--   Auxiliary expansion of the lifted prism form into the A² target coordinates.
--   It is the lifted-form comparison required by Proposition
--   `Auto.singlyCancellativeKernel_memW0` in the proof of
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6498-L6618
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6498-L6618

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

theorem Auto.aux_singlyCancellativeLift_prismForm_expand_A2Target
    (k d J : ℕ) (hJ : 1 ≤ J) (hk : 1 ≤ k)
    (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ) :
    prismBrascampLiebForm (k + 1 + d) (k + 1) (by omega) (by omega)
      (singlyCancellativeLift k J rho phi) (fun i x => F i x) =
      ∑ j : Fin J, ∫ z : aux_singlyCancellativeA2Target k d,
        aux_singlyCancellativeA2TargetKernelFactor k d (rho j) (phi j) z *
          aux_singlyCancellativeA2TargetCornerProduct k d (fun i x => F i x) z := by sorry
