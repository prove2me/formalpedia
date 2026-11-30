-- Prove2me | Theorems.hex_4f.hex_29.Thm_ProbabilityTheory_brownian_ae_eq_preBrownian
-- name    : ProbabilityTheory.brownian_ae_eq_preBrownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:39:57.828172+00:00
-- url     : https://prove2.me/theorems/4f29ae1e-0cb9-4751-8d2e-45015ad2b208
-- title:
--   Canonical Brownian modification property
-- statement:
--   At each fixed nonnegative time, canonical Brownian motion agrees almost surely with canonical pre-Brownian motion under the Gaussian projective limit measure.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L432-L434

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

theorem ProbabilityTheory.brownian_ae_eq_preBrownian (t : ℝ≥0) :
    brownian t =ᵐ[gaussianLimit] preBrownian t := by sorry
