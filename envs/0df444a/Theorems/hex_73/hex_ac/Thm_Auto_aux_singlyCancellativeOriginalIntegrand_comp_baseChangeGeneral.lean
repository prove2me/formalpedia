-- Prove2me | Theorems.hex_73.hex_ac.Thm_Auto_aux_singlyCancellativeOriginalIntegrand_comp_baseChangeGeneral
-- name    : Auto.aux_singlyCancellativeOriginalIntegrand_comp_baseChangeGeneral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:26.302125+00:00
-- url     : https://prove2.me/theorems/73ac9969-c13b-5698-9910-ce91ae9437e5
-- title:
--   Auto: aux singly Cancellative Original Integrand comp base Change General
-- statement:
--   Pointwise compatibility of the general base change with the raw integrand.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3798-L3819
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3798-L3819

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

theorem Auto.aux_singlyCancellativeOriginalIntegrand_comp_baseChangeGeneral
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    aux_singlyCancellativeOriginalIntegrand n k hk hkn rho phi F ∘
      aux_singlyCancellativeBaseChangeGeneral n k =
        aux_singlyCancellativeBaseIntegrand n k hk hkn rho phi F := by sorry
