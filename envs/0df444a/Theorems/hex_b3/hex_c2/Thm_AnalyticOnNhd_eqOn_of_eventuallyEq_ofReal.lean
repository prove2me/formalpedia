-- Prove2me | Theorems.hex_b3.hex_c2.Thm_AnalyticOnNhd_eqOn_of_eventuallyEq_ofReal
-- name    : AnalyticOnNhd.eqOn_of_eventuallyEq_ofReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:25:41.181103+00:00
-- url     : https://prove2.me/theorems/b3c222c4-7b29-419f-a042-581ada71600d
-- title:
--   Analytic On Nhd: eq On of eventually Eq of Real
-- statement:
--   Local one-variable uniqueness from agreement on a real germ.  This is the form useful when
--   the functions are only analytic on a connected continuation domain rather than entire.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/AnalyticUniqueness.lean#L29-L51
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/AnalyticUniqueness.lean#L29-L51

module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Topology
public section
noncomputable section

theorem AnalyticOnNhd.eqOn_of_eventuallyEq_ofReal {U : Set ℂ} {F G : ℂ → ℂ}
    {x₀ : ℝ} (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G U)
    (hU : IsPreconnected U) (hx₀ : (x₀ : ℂ) ∈ U)
    (hEq : ∀ᶠ x : ℝ in 𝓝 x₀, F (x : ℂ) = G (x : ℂ)) : Set.EqOn F G U := by sorry
