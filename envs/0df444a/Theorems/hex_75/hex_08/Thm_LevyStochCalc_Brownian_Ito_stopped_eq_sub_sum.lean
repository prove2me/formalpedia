-- Prove2me | Theorems.hex_75.hex_08.Thm_LevyStochCalc_Brownian_Ito_stopped_eq_sub_sum
-- name    : LevyStochCalc.Brownian.Ito.stopped_eq_sub_sum
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-20T19:03:48.774647+00:00
-- url     : https://prove2.me/theorems/75083494-584d-4de2-884b-8717bddafc23
-- title:
--   stopped eq sub sum
-- statement:
--   The source theorem `LevyStochCalc.Brownian.Ito.stopped_eq_sub_sum` is extracted from `LevyStochCalc.Brownian.ItoOptionalStopping`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_e5.hex_e7.Def_LevyStochCalc_Brownian_ItoOptionalStopping_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Optional stopping for the Itô integral, for a stopping time of finite range

Cutting the integrand off at a stopping time that takes finitely many values below the horizon
subtracts, for each of those values `c`, the increment of the integral across `(c, T]` weighted
by the event `{τ = c}`. That weight is known at `c` and the cut integrand is carried by `(c, T]`,
so it passes inside the integral; the resulting sum telescopes into the integral evaluated at
`τ ∧ T`.

## Main statements

* `LevyStochCalc.Brownian.Ito.hitInd`, `cutTerm` — the weight and the cut integrand.
* `LevyStochCalc.Brownian.Ito.stopped_eq_sub_sum` — the pathwise decomposition of the cut
  integrand.
* `LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_stopped` — the identity.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section Stopped

variable (τ : Ω → WithTop ℝ)

omit [IsProbabilityMeasure P] in

theorem _root_.LevyStochCalc.Brownian.Ito.stopped_eq_sub_sum (H : Ω → ℝ → ℝ) {t : ℝ} (J : Finset ℝ)
    (hJ0 : ∀ c ∈ J, 0 ≤ c) (hJt : ∀ c ∈ J, c < t)
    (hτJ : ∀ ω, (∃ c ∈ J, τ ω = ((c : ℝ) : WithTop ℝ)) ∨ ((t : ℝ) : WithTop ℝ) ≤ τ ω) :
    indTerm (Probability.stopped τ H) 0 t
      = fun ω s => indTerm H 0 t ω s - ∑ c ∈ J, cutTerm τ H c t ω s := by sorry
