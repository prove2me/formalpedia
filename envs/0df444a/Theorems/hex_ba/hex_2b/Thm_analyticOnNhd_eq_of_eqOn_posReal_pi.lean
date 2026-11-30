-- Prove2me | Theorems.hex_ba.hex_2b.Thm_analyticOnNhd_eq_of_eqOn_posReal_pi
-- name    : analyticOnNhd_eq_of_eqOn_posReal_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:25:45.617467+00:00
-- url     : https://prove2.me/theorems/ba2bc134-117d-4ee0-a619-2cfb1ec25100
-- title:
--   analytic On Nhd eq of eq On pos Real pi: analytic On Nhd eq of eq On pos Real pi
-- statement:
--   Two entire functions of finitely many complex variables which agree on all vectors of
--   strictly positive real parameters agree everywhere.  No complex-open agreement hypothesis is
--   needed.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/AnalyticUniqueness.lean#L67-L117
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/AnalyticUniqueness.lean#L67-L117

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

theorem analyticOnNhd_eq_of_eqOn_posReal_pi {ι : Type*} [Fintype ι]
    {F G : (ι → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F univ)
    (hG : AnalyticOnNhd ℂ G univ)
    (hEq : ∀ b : ι → ℝ, (∀ i, 0 < b i) →
      F (fun i ↦ (b i : ℂ)) = G (fun i ↦ (b i : ℂ))) : F = G := by sorry
