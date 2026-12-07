-- Prove2me | Theorems.hex_af.hex_88.Thm_Kyprianou_Ch10_Lamperti_occupation_measurable_of_joint
-- name    : Kyprianou.Ch10.Lamperti.occupation_measurable_of_joint
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T19:15:15.272684+00:00
-- url     : https://prove2.me/theorems/af8831e7-5348-59a3-9c5a-a037d32eac4b
-- title:
--   Measurability of the Lamperti occupation clock in the path variable
-- statement:
--   The occupation clock $\theta_t(\omega) = \int_0^t Y_s(\omega)\,ds$ (a Lebesgue integral into $\mathbb{R}_{\ge 0}^\infty$) is measurable in $\omega$ for every $t$, whenever the coordinate process $(s,\omega) \mapsto Y_s(\omega)$ is jointly measurable. This is the clock-measurability input for the inverse-clock measurability in the reverse Lamperti transform.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (Lamperti transformation); measurability sub-build M2 for the reverse direction (child c61fb091) and Theorem 10.14 clause 2, mission 18389c6b.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Lamperti.occupation_measurable_of_joint :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω),
      Measurable (fun p : Kyprianou.Ch10.Time × Ω => Y.process p.1 p.2) →
      ∀ t : Kyprianou.Ch10.Time,
        Measurable (fun ω : Ω => Kyprianou.Ch10.Clock.occupation Y.process ω t) := by
  sorry
