-- Prove2me | Theorems.hex_c6.hex_61.Thm_ProbabilityTheory_isKolmogorovProcess_brownian
-- name    : ProbabilityTheory.isKolmogorovProcess_brownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:39:28.415539+00:00
-- url     : https://prove2.me/theorems/c661c796-dde7-46b9-a4ed-86ea77ef6550
-- title:
--   Kolmogorov moment bounds for Brownian motion
-- statement:
--   For positive integer $n$, canonical Brownian motion satisfies the Kolmogorov process bound with exponents $2n$ and $n$ and constant $(2n-1)!!$.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L470-L477

import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/


open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

open ProbabilityTheory

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

end IsBrownianReal

-- for blueprint

-- for blueprint

theorem ProbabilityTheory.isKolmogorovProcess_brownian {n : ℕ} (hn : 0 < n) :
    IsKolmogorovProcess brownian gaussianLimit (2 * n) n
      (Nat.doubleFactorial (2 * n - 1)) := by sorry
