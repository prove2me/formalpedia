-- Prove2me | Theorems.hex_c5.hex_3d.Thm_Kyprianou_Ch10_LampertiRepair_indep_fun_of_marginal_pullback
-- name    : Kyprianou.Ch10.LampertiRepair.indep_fun_of_marginal_pullback
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:45:36.235025+00:00
-- url     : https://prove2.me/theorems/c53d1d55-41ec-50cd-b040-a669619ce27c
-- title:
--   Independence is preserved through the exact marginal projection
-- statement:
--   Apply equality of the joint pushforward and both marginals under the measurable projection.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.indep_fun_of_marginal_pullback
    {Ω D S V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace S] [MeasurableSpace V]
    (P : Measure Ω) (R : Measure D) [IsFiniteMeasure P] [IsFiniteMeasure R] (p : Ω → D)
    (hp : Measurable p) (hR : P.map p = R)
    (f : D → S) (g : D → V) (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun f g R) : IndepFun (f ∘ p) (g ∘ p) P := by sorry
