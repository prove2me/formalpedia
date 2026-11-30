-- Prove2me | Theorems.hex_ce.hex_a7.Thm_Auto_aux_integrable_singlyCancellativeCSFubiniIntegrand
-- name    : Auto.aux_integrable_singlyCancellativeCSFubiniIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:38.037305+00:00
-- url     : https://prove2.me/theorems/cea79327-cfdc-5e26-b63e-78c44b0ae84b
-- title:
--   Auto: aux integrable singly Cancellative CSFubini Integrand
-- statement:
--   Absolute integrability of the Fubini intermediary for Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  This supplies the Fubini
--   certificate in `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4036-L4055
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4036-L4055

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

theorem Auto.aux_integrable_singlyCancellativeCSFubiniIntegrand (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Integrable (aux_singlyCancellativeCSFubiniIntegrand n k hk hkn rho phi F) := by sorry
