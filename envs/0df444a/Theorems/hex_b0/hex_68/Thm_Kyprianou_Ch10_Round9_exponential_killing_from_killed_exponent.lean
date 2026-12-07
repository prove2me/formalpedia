-- Prove2me | Theorems.hex_b0.hex_68.Thm_Kyprianou_Ch10_Round9_exponential_killing_from_killed_exponent
-- name    : Kyprianou.Ch10.Round9.exponential_killing_from_killed_exponent
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T14:28:16.540041+00:00
-- url     : https://prove2.me/theorems/b0688c9f-51d7-510d-8589-a2f1a5ac7d17
-- title:
--   The zero-parameter killed Laplace exponent makes the killing time exponential
-- statement:
--   The killed Levy Laplace exponent of Theorem 10.2, specialised at the zero parameter, is exactly the statement that the killing time is exponential with rate T.killing: the survival probability of the kill at time t is exp (-(T.killing) * t). This is the missing interface between the killed exponent hypothesis and the exponential killing hypothesis required by the reverse Lamperti direction of Theorem 10.2, by Lemma 10.10 and by Exercise 10.2. The measurability of the survival event is stated explicitly, because the source statements do not assume it and it does not follow from the exponent hypothesis alone.
-- source:
--   Kyprianou (2006), Chapter 10; round nine ingredient for the untouched original obligations

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The zero-parameter killed Levy Laplace exponent is the exponential survival law of the killing time. -/

theorem Kyprianou.Ch10.Round9.exponential_killing_from_killed_exponent :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
        (kill : Ω → Kyprianou.Ch10.Mass)
        (T : Kyprianou.Ch10.Mechanism.Parameters),
      (∀ t : Kyprianou.Ch10.Time,
        MeasurableSet {ω | (t : Kyprianou.Ch10.Mass) < kill ω}) →
      Kyprianou.Ch10.HasKilledLaplaceExponent X kill T →
      ∀ x : ℝ,
        Kyprianou.Ch10.Killing.HasExponentialKilling
          (X.law x) kill T.killing := by
  sorry
