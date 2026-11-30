-- Prove2me | Theorems.hex_a5.hex_fd.Thm_Auto_aux_doublyCancellativeCSRawTargetIntegral_apply
-- name    : Auto.aux_doublyCancellativeCSRawTargetIntegral_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:02.742333+00:00
-- url     : https://prove2.me/theorems/a5fd8b97-b214-53d3-bc30-5984a703f97a
-- title:
--   Auto: aux doubly Cancellative CSRaw Target Integral apply
-- statement:
--   The scalar fibre integral of the target raw pairing is the product of the
--   kernel factor and the two scalar brackets in the doubly-cancellative
--   manuscript calculation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8607-L8622
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8607-L8622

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

theorem Auto.aux_doublyCancellativeCSRawTargetIntegral_apply (k : ℕ)
    (rho : KKernel (k + 1)) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ)
    (p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1)) :
    (∫ s : ℝ, aux_doublyCancellativeCSRawTargetIntegrand k rho phi F (p, s)) =
      aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p *
        aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega) phi F p *
          aux_doublyCancellativeCSRawB k phi F p := by sorry
