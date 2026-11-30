-- Prove2me | Theorems.hex_ca.hex_dd.Thm_continuousOn_holA_integrand
-- name    : continuousOn_holA_integrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:57:32.786815+00:00
-- url     : https://prove2.me/theorems/cadd5615-dd7c-5c33-9556-f93f9e4a38b5
-- title:
--   continuous On hol A integrand: continuous On hol A integrand
-- statement:
--   The continuous On hol A integrand construction uses the continuous On hol A integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1226-L1236
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1226-L1236

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem continuousOn_holA_integrand (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (fun θ => ((jac G r θ : ℝ) : ℂ) • (star (holW G k r θ) * projE0 * holW G k r θ))
      (Icc 0 (2 * π)) := by sorry
