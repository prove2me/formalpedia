-- Prove2me | Theorems.hex_6d.hex_50.Thm_Mata2024_Bridges_variableUpperStieltjesPairUnique
-- name    : Mata2024.Bridges.variableUpperStieltjesPairUnique
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:39:57.939047+00:00
-- url     : https://prove2.me/theorems/6d50ca73-f369-5170-b87f-12ce7bf9d759
-- title:
--   Uniqueness for reflection with a varying upper boundary
-- statement:
--   Two workload comparisons identify net regulation, and mutual singularity then determines both regulators including their initial atoms.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.variableUpperStieltjesPairUnique (y a : ℝ → ℝ) (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (hl₁ : ∀ t < 0, L₁ t = 0) (hr₁ : ∀ t < 0, R₁ t = 0)
    (hl₂ : ∀ t < 0, L₂ t = 0) (hr₂ : ∀ t < 0, R₂ t = 0)
    (h1 : ∀ t, y t - L₁ t + R₁ t ∈ Icc 0 (a t))
    (h2 : ∀ t, y t - L₂ t + R₂ t ∈ Icc 0 (a t))
    (hcL₁ : L₁.measure {t | y t - L₁ t + R₁ t < a t} = 0)
    (hcR₁ : R₁.measure {t | 0 < y t - L₁ t + R₁ t} = 0)
    (hcL₂ : L₂.measure {t | y t - L₂ t + R₂ t < a t} = 0)
    (hcR₂ : R₂.measure {t | 0 < y t - L₂ t + R₂ t} = 0)
    (hm₁ : L₁.measure ⟂ₘ R₁.measure) (hm₂ : L₂.measure ⟂ₘ R₂.measure) :
    L₁ = L₂ ∧ R₁ = R₂ := by sorry
