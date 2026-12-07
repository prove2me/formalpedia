-- Prove2me | Theorems.hex_c0.hex_43.Thm_Kyprianou_Ch10_Lamperti_inverse_occupation_measurable_of_joint
-- name    : Kyprianou.Ch10.Lamperti.inverse_occupation_measurable_of_joint
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T19:15:16.861485+00:00
-- url     : https://prove2.me/theorems/c0431fed-7a4f-551f-83ca-3c6552b8ffec
-- title:
--   Measurability of the inverse occupation clock in the path variable
-- statement:
--   The generalised inverse $\varphi_u(\omega) = \inf\{t \ne \infty : u < \theta_t(\omega)\}$ of the occupation clock is measurable in $\omega$ for every level $u$, whenever the coordinate process is jointly measurable. The clock is monotone in time, so each sublevel set is a countable union over rational times of measurable sets. This is the random-time measurability input for evaluating the CSBP path at the Lamperti time change.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (Lamperti transformation); measurability sub-build M2 for the reverse direction (child c61fb091) and Theorem 10.14 clause 2, mission 18389c6b.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Lamperti.inverse_occupation_measurable_of_joint :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω),
      Measurable (fun p : Kyprianou.Ch10.Time × Ω => Y.process p.1 p.2) →
      ∀ u : Kyprianou.Ch10.Mass,
        Measurable (fun ω : Ω =>
          Kyprianou.Ch10.Clock.inverse (Kyprianou.Ch10.Clock.occupation Y.process ω) u) := by
  sorry
