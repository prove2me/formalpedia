-- Prove2me | Theorems.hex_88.hex_36.Thm_Auto_aux_integrable_singlyCancellativeLiftExpandedPrismIntegrand
-- name    : Auto.aux_integrable_singlyCancellativeLiftExpandedPrismIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:20.552498+00:00
-- url     : https://prove2.me/theorems/8836283c-f951-5907-8772-243998bc6bd0
-- title:
--   Auto: aux integrable singly Cancellative Lift Expanded Prism Integrand
-- statement:
--   Absolute integrability of the raw lifted-kernel prism integrand.  This is the
--   Fubini certificate used immediately to identify the first squared
--   Cauchy--Schwarz term with the level-`k+1` prism form.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6047-L6137
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6047-L6137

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

theorem Auto.aux_integrable_singlyCancellativeLiftExpandedPrismIntegrand
    (n k : ℕ) (hk1 : 1 ≤ k + 1) (hkn1 : k + 1 ≤ n)
    (rho : KKernel k) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Integrable (fun p : ((RealVector (k + 1) × ℝ) × ℝ) × RealVector n =>
      aux_singlyCancellativeLiftExpandedKernel k rho phi p.1 *
        ∏ h : Fin (k + 1) → Fin 2, ∏ i : Fin (n - (k + 1) + 1),
          F (prismIndex hk1 hkn1 i)
            (aux_prismPullback n (k + 1) hkn1 h i p.1.1.1 p.1.1.2 p.2)) := by sorry
