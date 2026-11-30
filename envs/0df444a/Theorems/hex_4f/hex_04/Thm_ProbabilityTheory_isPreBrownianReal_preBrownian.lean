-- Prove2me | Theorems.hex_4f.hex_04.Thm_ProbabilityTheory_isPreBrownianReal_preBrownian
-- name    : ProbabilityTheory.isPreBrownianReal_preBrownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:39:14.079074+00:00
-- url     : https://prove2.me/theorems/4f04d36f-666a-4e2d-9d69-3a772c763450
-- title:
--   Canonical process satisfies the pre-Brownian predicate
-- statement:
--   The canonical pre-Brownian process under the Gaussian projective limit measure satisfies the real pre-Brownian predicate.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L375-L376

import Definitions.hex_45.hex_7a.Def_BrownianMotion_Gaussian_BrownianMotion_F002_BM8fd8dc52
import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003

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

theorem ProbabilityTheory.isPreBrownianReal_preBrownian : IsPreBrownianReal preBrownian gaussianLimit := by sorry
