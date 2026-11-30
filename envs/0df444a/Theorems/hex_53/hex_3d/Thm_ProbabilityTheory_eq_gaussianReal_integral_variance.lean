-- Prove2me | Theorems.hex_53.hex_3d.Thm_ProbabilityTheory_eq_gaussianReal_integral_variance
-- name    : ProbabilityTheory.eq_gaussianReal_integral_variance
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:27:11.171126+00:00
-- url     : https://prove2.me/theorems/533d7fee-b3de-57fd-8782-411deb74b51f
-- title:
--   Probability Theory: eq gaussian Real integral variance
-- statement:
--   The source theorem `ProbabilityTheory.eq_gaussianReal_integral_variance` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeasureTheory.lean#L56-L58

import Definitions.hex_96.hex_26.Def_BrownianMotion_Auxiliary_MeasureTheory_F000_BM8fd8dc52


/-!
# Measure theory lemmas to be upstreamed to Mathlib
-/


open MeasureTheory WithLp

open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

section CondExp

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {f g : Ω → E}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

end CondExp

                                     

open ProbabilityTheory

theorem ProbabilityTheory.eq_gaussianReal_integral_variance {μ : Measure ℝ} {m : ℝ} {v : ℝ≥0}
    (h : μ = gaussianReal m v) : μ = gaussianReal μ[id] Var[id; μ].toNNReal := by sorry
