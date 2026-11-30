-- Prove2me | Theorems.hex_b7.hex_b1.Thm_Auto_aux_doublyCancellativeCSRawTargetIntegrand_comp_shear
-- name    : Auto.aux_doublyCancellativeCSRawTargetIntegrand_comp_shear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:01:23.082141+00:00
-- url     : https://prove2.me/theorems/b7b18952-1849-5427-97b0-95d2b990ab8c
-- title:
--   Auto: aux doubly Cancellative CSRaw Target Integrand comp shear
-- statement:
--   The raw pairing shear converts the source-side Fubini integrand into the
--   target-side pairing integrand. This is the literal change of variables that
--   creates the second scalar bracket in the doubly-cancellative proof.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8629-L8658
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8629-L8658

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

theorem Auto.aux_doublyCancellativeCSRawTargetIntegrand_comp_shear (k : ℕ)
    (rho : KKernel (k + 1)) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    aux_doublyCancellativeCSRawTargetIntegrand k rho phi F ∘
      aux_doublyCancellativeRawPairingShear k =
      aux_doublyCancellativeCSRawSourceIntegrand k rho phi F := by sorry
