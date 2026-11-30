-- Prove2me | Theorems.hex_6f.hex_01.Thm_LevyStochCalc_Poisson_ae_eq_top_superposition
-- name    : LevyStochCalc.Poisson.ae_eq_top_superposition
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-18T22:22:30.680692+00:00
-- url     : https://prove2.me/theorems/6f01bead-30ea-4573-807c-8b0d0eb16e70
-- title:
--   ae eq top superposition
-- statement:
--   The source theorem `LevyStochCalc.Poisson.ae_eq_top_superposition` is extracted from `LevyStochCalc.Poisson.PoissonSuperposition`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_2c.hex_39.Def_LevyStochCalc_Poisson_PoissonSuperposition_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Superposition of independent Poisson pieces

Given weights `r p ≥ 0` and probability laws `ρ p` on a measurable space `𝓧`, indexed by a
countable type, the *superposition* is the random measure `N = ∑ₚ Nₚ` where the pieces
`Nₚ = ∑_{j < Kₚ} δ_{X_{p,j}}` are independent, `Kₚ` is Poisson with mean `r p`, and the marks
`X_{p,j}` are independent with law `ρ p`. Its intensity is `Λ = ∑ₚ r p • ρ p`.

The sample space is the product `ι → ULift ℕ × (ℕ → 𝓧)` with the product law, and the
distributional facts about a single piece reduce to Poisson splitting.
-/

open MeasureTheory ProbabilityTheory Complex Filter Function Topology
open scoped NNReal ENNReal

namespace LevyStochCalc.Poisson

universe u

section Piece

variable {𝓧 : Type u} [MeasurableSpace 𝓧]

variable {ι : Type*} (r : ι → ℝ≥0) (ρ : ι → Measure 𝓧) [∀ p, IsProbabilityMeasure (ρ p)]

variable {r ρ}

variable (r ρ)

variable {r ρ}

variable (r ρ)

variable [Countable ι]

end Piece

section Exhaustion

end Exhaustion

section Law

variable {𝓧 : Type u} [MeasurableSpace 𝓧] {ι : Type*} (r : ι → ℝ≥0) (ρ : ι → Measure 𝓧)
  [∀ p, IsProbabilityMeasure (ρ p)]

variable {r ρ}

variable (r ρ)

variable [Countable ι]

theorem _root_.LevyStochCalc.Poisson.ae_eq_top_superposition {B : Set 𝓧} (hB : MeasurableSet B)
    (hinf : superIntensity r ρ B = ⊤) :
    ∀ᵐ ω ∂(superLaw r ρ), superposition ω B = ⊤ := by sorry
