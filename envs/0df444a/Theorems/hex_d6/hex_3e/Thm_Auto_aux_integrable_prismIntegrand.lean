-- Prove2me | Theorems.hex_d6.hex_3e.Thm_Auto_aux_integrable_prismIntegrand
-- name    : Auto.aux_integrable_prismIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:01:17.575061+00:00
-- url     : https://prove2.me/theorems/d63ef9a4-e922-593a-ad1c-4b1d66d2b245
-- title:
--   Auto: aux integrable prism Integrand
-- statement:
--   Auxiliary absolute integrability of the raw prism-form integrand.  It combines
--   one integrable Schwartz factor with the kernel after the measure-preserving
--   prism pullback, and bounds all remaining Schwartz factors by their zeroth
--   Schwartz seminorms.  This supplies the Fubini hypotheses used in the
--   cancellation and positivity arguments.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2582-L2719
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L2582-L2719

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

theorem Auto.aux_integrable_prismIntegrand (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (K : KKernel k) (hK : MemW0 K)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Integrable (fun p : (RealVector k × RealVector k) × RealVector (n - k + 1) =>
      K (p.1.2 - p.1.1, coordinateSum p.1.1 + coordinateSum p.2) *
        ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i) (prismPoint hk hkn p.1 p.2 h i)) := by sorry
