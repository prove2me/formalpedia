-- Prove2me | Theorems.hex_7a.hex_78.Thm_Auto_aux_doublyCancellativeCS_rawBaseIntegral_eq_rawSourceIntegral
-- name    : Auto.aux_doublyCancellativeCS_rawBaseIntegral_eq_rawSourceIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:56.799456+00:00
-- url     : https://prove2.me/theorems/7a78c096-ba46-4c9e-baa1-64957b812dcd
-- title:
--   Auto: aux doubly Cancellative CS raw Base Integral eq raw Source Integral
-- statement:
--   Auxiliary Fubini reassociation from raw base variables to the source-side raw
--   pairing integrand. It records the exact integral identity before the final
--   Haar shear.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8854-L8885
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8854-L8885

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

theorem Auto.aux_doublyCancellativeCS_rawBaseIntegral_eq_rawSourceIntegral (k : ℕ)
    (rho : KKernel (k + 1)) (hrho : MemW0 rho) (phi : ℝ → ℝ)
    (hphi : MemW0 phi)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    (∫ p : aux_doublyCancellativeCSRawBaseSpace k × ℝ,
      aux_doublyCancellativeCSRawBaseIntegrand k rho phi F p) =
      ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ,
        aux_doublyCancellativeCSRawSourceIntegrand k rho phi F p := by sorry
