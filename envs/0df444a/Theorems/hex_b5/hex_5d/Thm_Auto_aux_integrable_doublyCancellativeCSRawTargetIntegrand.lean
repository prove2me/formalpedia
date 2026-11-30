-- Prove2me | Theorems.hex_b5.hex_5d.Thm_Auto_aux_integrable_doublyCancellativeCSRawTargetIntegrand
-- name    : Auto.aux_integrable_doublyCancellativeCSRawTargetIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:01:32.281766+00:00
-- url     : https://prove2.me/theorems/b55d6f61-deb4-57de-91b3-5a7ab16d385f
-- title:
--   Auto: aux integrable doubly Cancellative CSRaw Target Integrand
-- statement:
--   Absolute integrability of the target-side unintegrated raw pairing. It is
--   transported from the source-side Fubini certificate by the Haar-preserving
--   raw pairing shear.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8665-L8684
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8665-L8684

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

theorem Auto.aux_integrable_doublyCancellativeCSRawTargetIntegrand (k : ℕ)
    (rho : KKernel (k + 1)) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    Integrable (aux_doublyCancellativeCSRawTargetIntegrand k rho phi F) := by sorry
