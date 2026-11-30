-- Prove2me | Theorems.hex_c4.hex_e9.Thm_ProbabilityTheory_hasLaw_restrict_preBrownian
-- name    : ProbabilityTheory.hasLaw_restrict_preBrownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:34:49.141275+00:00
-- url     : https://prove2.me/theorems/c4e9351f-5535-54c9-88a4-b3e7e37c5d60
-- title:
--   Finite-dimensional pre-Brownian laws
-- statement:
--   Restriction of the canonical pre-Brownian path to a finite set of times has the corresponding Gaussian projective family law.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L382-L384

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

-- for blueprint

theorem ProbabilityTheory.hasLaw_restrict_preBrownian (I : Finset ℝ≥0) :
    HasLaw (fun ω ↦ I.restrict (preBrownian · ω)) (gaussianProjectiveFamily I) gaussianLimit := by sorry
