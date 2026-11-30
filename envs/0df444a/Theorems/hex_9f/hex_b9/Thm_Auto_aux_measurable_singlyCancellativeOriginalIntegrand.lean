-- Prove2me | Theorems.hex_9f.hex_b9.Thm_Auto_aux_measurable_singlyCancellativeOriginalIntegrand
-- name    : Auto.aux_measurable_singlyCancellativeOriginalIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:45.08135+00:00
-- url     : https://prove2.me/theorems/9fb9bf8a-dab7-54d1-97fc-d34f8d1a28c3
-- title:
--   Auto: aux measurable singly Cancellative Original Integrand
-- statement:
--   Measurability of the original-coordinate raw integrand.  It is needed to
--   transport its integrability through the global prism-coordinate map.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3450-L3493
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3450-L3493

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

theorem Auto.aux_measurable_singlyCancellativeOriginalIntegrand (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Measurable (aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F) := by sorry
