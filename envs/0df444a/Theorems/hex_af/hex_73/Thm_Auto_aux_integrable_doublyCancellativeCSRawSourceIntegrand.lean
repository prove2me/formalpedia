-- Prove2me | Theorems.hex_af.hex_73.Thm_Auto_aux_integrable_doublyCancellativeCSRawSourceIntegrand
-- name    : Auto.aux_integrable_doublyCancellativeCSRawSourceIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:24.381853+00:00
-- url     : https://prove2.me/theorems/af73edf5-ae4f-5d2f-9293-37e3d0bd461c
-- title:
--   Auto: aux integrable doubly Cancellative CSRaw Source Integrand
-- statement:
--   Absolute integrability of the source-side raw pairing integrand. This is the
--   Fubini certificate used before shearing the inner kernel scalar into the
--   second bracket.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8512-L8520
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8512-L8520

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

theorem Auto.aux_integrable_doublyCancellativeCSRawSourceIntegrand (k : ℕ)
    (rho : KKernel (k + 1)) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    Integrable (aux_doublyCancellativeCSRawSourceIntegrand k rho phi F) := by sorry
