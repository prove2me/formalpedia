-- Prove2me | Theorems.hex_52.hex_32.Thm_Noba2018_Periodic_Bridges_classicalExpectedBudgetFromMeshLimits
-- name    : Noba2018.Periodic.Bridges.classicalExpectedBudgetFromMeshLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:04:54.469239+00:00
-- url     : https://prove2.me/theorems/52322bce-237f-54d7-8bfd-9dea0c361ee2
-- title:
--   classicalExpectedBudgetFromMeshLimits
-- statement:
--   Pass from the finite stopped classical dividend mesh to the actual cash, terminal value and expected budget.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_3b.hex_52.Thm_LoeffenRenaud2010_Bridges_real_dominated_path_budget_limits

open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false


/-- Turn finite pathwise cash budgets with one vanishing last-cell excess
into the integrable expected terminal-and-cash budget at the stop. -/

theorem Noba2018.Periodic.Bridges.classicalExpectedBudgetFromMeshLimits {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T C D J : ℕ → Ω → ℝ) (term cash : Ω → ℝ)
    (w drift M B : ℝ) (hDrift : drift ≤ 0)
    (hTm : ∀ m, AEStronglyMeasurable (T m) P)
    (hCm : ∀ m, AEStronglyMeasurable (C m) P)
    (hJm : ∀ m, AEStronglyMeasurable (J m) P)
    (hTb : ∀ m, ∀ᵐ ω ∂P, ‖T m ω‖ ≤ M)
    (hCb : ∀ m, ∀ᵐ ω ∂P, ‖C m ω‖ ≤ B)
    (hJb : ∀ m, ∀ᵐ ω ∂P, ‖J m ω‖ ≤ B)
    (hTl : ∀ᵐ ω ∂P, Tendsto (fun m => T m ω) atTop (𝓝 (term ω)))
    (hCl : ∀ᵐ ω ∂P, Tendsto (fun m => C m ω) atTop (𝓝 (cash ω)))
    (hJl : ∀ᵐ ω ∂P, Tendsto (fun m => J m ω) atTop (𝓝 0))
    (hD : ∀ m, Integrable (D m) P)
    (hDl : Tendsto (fun m => ∫ ω, D m ω ∂P) atTop (𝓝 drift))
    (hRow : ∀ m, ∀ᵐ ω ∂P, T m ω + C m ω ≤ w + D m ω + J m ω) :
    Integrable term P ∧ Integrable cash P ∧
      (∫ ω, term ω + cash ω ∂P) ≤ w := by sorry
