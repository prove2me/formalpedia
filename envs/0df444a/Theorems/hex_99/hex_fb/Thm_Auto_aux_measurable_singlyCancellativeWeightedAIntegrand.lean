-- Prove2me | Theorems.hex_99.hex_fb.Thm_Auto_aux_measurable_singlyCancellativeWeightedAIntegrand
-- name    : Auto.aux_measurable_singlyCancellativeWeightedAIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:22.498911+00:00
-- url     : https://prove2.me/theorems/99fb926f-ae29-4d3a-8765-3a9f69e6c158
-- title:
--   Auto: aux measurable singly Cancellative Weighted AIntegrand
-- statement:
--   Auxiliary measurability of the weighted A-fibre integrand in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  It is used by
--   `aux_memLp_singlyCancellativeCSRawA_of_integrable_source`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5595-L5617
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5595-L5617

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

theorem Auto.aux_measurable_singlyCancellativeWeightedAIntegrand (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Measurable (aux_singlyCancellativeWeightedAIntegrand n k hk hkn rho phi F) := by sorry
