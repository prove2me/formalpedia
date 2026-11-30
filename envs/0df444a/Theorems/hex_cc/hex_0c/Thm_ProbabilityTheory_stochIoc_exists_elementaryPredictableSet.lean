-- Prove2me | Theorems.hex_cc.hex_0c.Thm_ProbabilityTheory_stochIoc_exists_elementaryPredictableSet
-- name    : ProbabilityTheory.stochIoc.exists_elementaryPredictableSet
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:09:22.969081+00:00
-- url     : https://prove2.me/theorems/cc0cf548-2ad3-4c09-8992-50c1dd2d29cf
-- title:
--   Probability Theory stoch Ioc: exists elementary Predictable Set
-- statement:
--   The source theorem `ProbabilityTheory.stochIoc.exists_elementaryPredictableSet` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/StochasticInterval.lean#L154-L193

import Definitions.hex_e9.hex_15.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F000_BM8fd8dc52
import Definitions.hex_81.hex_5e.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F000
import Definitions.hex_b3.hex_73.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F002

/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/

/-!
# Stochastic intervals

This file defines the **stochastic intervals** `[[σ,τ]]`, `[[σ,τ[[`, `]]σ,τ]]`,
`]]σ,τ[[` and the graph `[[σ]]` (blueprint `def:stochasticInterval`), and proves
that `]]σ,τ]]` is an `ElementaryPredictableSet` for bounded stopping times on `ℕ`
(blueprint `lem:elementaryPredictableSet_stochasticInterval`, issue
<https://github.com/RemyDegenne/brownian-motion/issues/440>).

For `σ, τ : Ω → T ∪ {∞}` (modelled as `Ω → WithTop ι`) over a time domain `ι`, a
stochastic interval is the subset of `ι × Ω` cut out by comparing the time
coordinate with `σ` and `τ`. Note these are subsets of `ι × Ω`, *not* of
`WithTop ι × Ω` — the time coordinate is a genuine time.

## Main definitions

* `stochIcc`, `stochIco`, `stochIoc`, `stochIoo` — the four
  stochastic intervals `[[σ,τ]]`, `[[σ,τ[[`, `]]σ,τ]]`, `]]σ,τ[[`.
* `stochGraph` — the graph `[[σ]] = {(t, ω) | t = σ ω}`.

## Main results

* `stochIoc.exists_elementaryPredictableSet` — for stopping times `σ, τ` with
  `τ` bounded by `n` on `ℕ`, the interval `]]σ,τ]]` is an `ElementaryPredictableSet`.
  It decomposes as the finite disjoint union `⋃_{i < n} (i, i+1] × {σ ≤ i < τ}`
  of predictable rectangles, which is exactly the data of an
  `ElementaryPredictableSet`. Only `τ` need be bounded (not `σ`).
-/


open MeasureTheory Set

open ProbabilityTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Stochastic intervals (general time domain) -/

section Defs
variable [Preorder ι]

end Defs

/-! ### `]]σ,τ]]` on `ℕ`: an elementary predictable set

The blueprint decomposition `]]σ,τ]] = ⋃ₖ (k-1, k] × {σ ≤ k-1 < τ}`. We index by
the *left* endpoint `i = k - 1`, so the building blocks are
`(i, i+1] × {σ ≤ i < τ}` for `i : ℕ`. -/

open ProbabilityTheory.stochIoc

variable {𝓕 : Filtration ℕ mΩ} {σ τ : Ω → ℕ∞}

-- TODO: turn `ElementaryPredictableSet` into a predicate?

theorem ProbabilityTheory.stochIoc.exists_elementaryPredictableSet (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    {n : ℕ} (hτn : ∀ ω, τ ω ≤ n) :
    ∃ S : ElementaryPredictableSet 𝓕, (S : Set (ℕ × Ω)) = stochIoc σ τ := by sorry
