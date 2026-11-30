-- Prove2me | Theorems.hex_7a.hex_dc.Thm_Auto_aux_doublyCancellativeCS_originalIntegral_eq_rawBaseIntegral
-- name    : Auto.aux_doublyCancellativeCS_originalIntegral_eq_rawBaseIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:48.057837+00:00
-- url     : https://prove2.me/theorems/7adc3cb2-f5b2-4c08-acd7-f912195665bb
-- title:
--   Auto: aux doubly Cancellative CS original Integral eq raw Base Integral
-- statement:
--   Auxiliary Haar change of variables from the original-coordinate integrand to
--   the raw base integrand used in the top-dimensional Fubini expansion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8813-L8847
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8813-L8847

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

theorem Auto.aux_doublyCancellativeCS_originalIntegral_eq_rawBaseIntegral (k : ℕ)
    (rho : KKernel (k + 1)) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ)
    (hmeas : AEStronglyMeasurable
      (aux_doublyCancellativeCSOriginalIntegrand (k + 1 + 1) (k + 1)
        (by omega) (by omega) rho phi F) volume) :
    (∫ p : aux_doublyCancellativeCSOriginalSpace (k + 1 + 1) (k + 1),
      aux_doublyCancellativeCSOriginalIntegrand (k + 1 + 1) (k + 1)
        (by omega) (by omega) rho phi F p) =
      ∫ p : aux_doublyCancellativeCSRawBaseSpace k × ℝ,
        aux_doublyCancellativeCSRawBaseIntegrand k rho phi F p := by sorry
