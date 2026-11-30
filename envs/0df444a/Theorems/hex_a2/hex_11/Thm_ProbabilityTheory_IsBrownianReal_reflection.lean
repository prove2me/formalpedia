-- Prove2me | Theorems.hex_a2.hex_11.Thm_ProbabilityTheory_IsBrownianReal_reflection
-- name    : ProbabilityTheory.IsBrownianReal.reflection
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T07:03:53.954429+00:00
-- url     : https://prove2.me/theorems/a2115d0c-ecb2-4c29-a2bb-ea27bd9045b5
-- title:
--   Brownian reflection principle
-- statement:
--   For a real Brownian motion and positive time, the probability that the running supremum reaches a nonnegative level is twice the upper tail probability of the terminal coordinate. This source obligation remains open.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/IteratedLogarithm.lean#L34-L37

import Definitions.hex_19.hex_87.Def_BrownianMotion_Gaussian_BrownianMotion_F001_BM8fd8dc52
import Definitions.hex_c5.hex_27.Def_BrownianMotion_Gaussian_BrownianMotion_F004
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli

/-
Copyright (c) 2026 Joris van Winden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joris van Winden
-/

/-!
This file proves the **law of the iterated logarithm** for Brownian motion, which provides sharp
asymptotics for the limsup of B_t as t tends to infinity.

The main theorem is `IsBrownianReal.ae_limsup_div_sqrt_log_log_eq_one`, which proves that if $B_t$
is a Brownian motion, it holds almost surely that
$\limsup_{t → ∞} \frac{B_t}{\sqrt{2 \log \log t}} = 1$.
-/


open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

open ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {X}

theorem ProbabilityTheory.IsBrownianReal.reflection (hX : IsBrownianReal X P) {t : ℝ≥0} {c : ℝ}
    (ht : 0 < t) (hc : 0 ≤ c) :
    P.real {ω | c ≤ ⨆ s ≤ t, (X s ω).toEReal} = 2 * P.real {ω | c ≤ X t ω} := by sorry
