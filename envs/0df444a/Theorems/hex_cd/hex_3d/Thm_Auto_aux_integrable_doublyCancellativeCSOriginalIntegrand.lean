-- Prove2me | Theorems.hex_cd.hex_3d.Thm_Auto_aux_integrable_doublyCancellativeCSOriginalIntegrand
-- name    : Auto.aux_integrable_doublyCancellativeCSOriginalIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:40.653454+00:00
-- url     : https://prove2.me/theorems/cd3dc992-339b-58fd-a21d-6c5e162895b3
-- title:
--   Auto: aux integrable doubly Cancellative CSOriginal Integrand
-- statement:
--   Absolute integrability of the original-coordinate doubled raw integrand.
--   This is the Fubini certificate for the raw pairing identity in Proposition
--   `Auto.doublyCancellativeKernel_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7324-L7341
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7324-L7341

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

theorem Auto.aux_integrable_doublyCancellativeCSOriginalIntegrand
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Integrable (aux_doublyCancellativeCSOriginalIntegrand n k hk hkn rho phi F) := by sorry
