-- Prove2me | Theorems.hex_c6.hex_56.Thm_ProbabilityTheory_IsBrownianReal_mk_ae_forall_eq
-- name    : ProbabilityTheory.IsBrownianReal.mk_ae_forall_eq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:14:07.531084+00:00
-- url     : https://prove2.me/theorems/c65629ea-6571-53d8-b2a8-990155d818f6
-- title:
--   Indistinguishability of Brownian motion and its modification
-- statement:
--   Almost surely, a real Brownian process agrees with its canonical modification at all nonnegative times simultaneously.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L202-L205

import Definitions.hex_13.hex_83.Def_BrownianMotion_Gaussian_BrownianMotion_F000_BM8fd8dc52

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


variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

theorem ProbabilityTheory.IsBrownianReal.mk_ae_forall_eq (h : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (h.toIsPreBrownianReal.mk) t ω = X t ω := by sorry
