-- Prove2me | Theorems.hex_61.hex_dd.Thm_Auto_aux_singlyCancellativeOriginalIntegrand_comp_globalToOriginal
-- name    : Auto.aux_singlyCancellativeOriginalIntegrand_comp_globalToOriginal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:17:15.605678+00:00
-- url     : https://prove2.me/theorems/61ddcc19-c3e8-5117-b555-cbc13ab11553
-- title:
--   Auto: aux singly Cancellative Original Integrand comp global To Original
-- statement:
--   Pointwise compatibility of the original raw integrand with the global raw
--   integrand.  This is the finite-coordinate identity that transfers the
--   existing global integrability certificate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3544-L3573
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3544-L3573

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

theorem Auto.aux_singlyCancellativeOriginalIntegrand_comp_globalToOriginal
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F ∘
      aux_singlyCancellativeGlobalToOriginal n k hkn =
        aux_singlyCancellativeGlobalOriginalIntegrand n k hk hkn rho phi F := by sorry
