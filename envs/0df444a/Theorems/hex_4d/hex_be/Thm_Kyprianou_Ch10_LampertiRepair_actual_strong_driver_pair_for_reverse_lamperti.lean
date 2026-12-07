-- Prove2me | Theorems.hex_4d.hex_be.Thm_Kyprianou_Ch10_LampertiRepair_actual_strong_driver_pair_for_reverse_lamperti
-- name    : Kyprianou.Ch10.LampertiRepair.actual_strong_driver_pair_for_reverse_lamperti
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:26:55.102483+00:00
-- url     : https://prove2.me/theorems/4dbefc95-8574-588c-bc75-0f88469690f2
-- title:
--   A genuine killed and raw driver pair with full stationary future increments
-- statement:
--   The same reflected triplet, independent killing clock and actual positive driver also carry the whole future law independent of the full observed prefix.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_strong_driver_pair_for_reverse_lamperti (T : Mechanism.Parameters) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (D : Levy.PositiveJumpPaths Ω) (Q : Measure Mass)
        (X : Levy.PositiveJumpPaths (Ω × Mass)),
        IsProbabilityMeasure Q ∧ Nonempty Ω ∧
        Levy.HasLevyLaw D ∧
        (∀ d q : Time,
          (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * D.path d w))) ∂D.law 0) =
            ENNReal.ofReal (Real.exp ((d : ℝ) * (Mechanism.psi T q + (T.killing : ℝ))))) ∧
        Killing.HasExponentialKilling Q id T.killing ∧
        (∀ x, X.law x = (D.law x).prod Q) ∧ (∀ t p, X.path t p = D.path t p.1) ∧
        Levy.HasLevyLaw X ∧
        Measurable (fun u : Time × (Ω × Mass) => X.path u.1 u.2) ∧
        IndependentKilling X Prod.snd ∧ HasKilledLaplaceExponent X Prod.snd T ∧
        Killing.HasExponentialKilling (X.law 0) Prod.snd T.killing ∧
        (∀ x : ℝ, (¬ ∀ᵐ w ∂D.law x, Monotone (fun t => D.path t w)) →
          ∀ᵐ z ∂X.law 0, Levy.firstStrictNegative X.path z = 0) ∧
        (∀ x a, IndepFun (fun w t => D.path (min t a) w)
          (fun w t => D.path (a+t) w - D.path a w) (D.law x) ∧
          (D.law x).map (fun w t => D.path (a+t) w-D.path a w) =
            (D.law 0).map (fun w t => D.path t w)) := by
  sorry
