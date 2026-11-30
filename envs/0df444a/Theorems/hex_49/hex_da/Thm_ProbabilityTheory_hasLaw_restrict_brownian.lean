-- Prove2me | Theorems.hex_49.hex_da.Thm_ProbabilityTheory_hasLaw_restrict_brownian
-- name    : ProbabilityTheory.hasLaw_restrict_brownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:38:57.715681+00:00
-- url     : https://prove2.me/theorems/49da42fb-53b4-40bc-b233-23a3450ec981
-- title:
--   Finite-dimensional Brownian distributions
-- statement:
--   The restriction of a canonical Brownian path to any finite set of times has the corresponding Gaussian projective family law.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L451-L453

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

theorem ProbabilityTheory.hasLaw_restrict_brownian {I : Finset ℝ≥0} :
    HasLaw (fun ω ↦ I.restrict (brownian · ω)) (gaussianProjectiveFamily I) gaussianLimit := by sorry
