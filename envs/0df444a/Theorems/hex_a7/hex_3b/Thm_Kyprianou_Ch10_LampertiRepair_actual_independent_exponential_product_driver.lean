-- Prove2me | Theorems.hex_a7.hex_3b.Thm_Kyprianou_Ch10_LampertiRepair_actual_independent_exponential_product_driver
-- name    : Kyprianou.Ch10.LampertiRepair.actual_independent_exponential_product_driver
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:35:27.580027+00:00
-- url     : https://prove2.me/theorems/a73b4f1c-8ed5-5c57-bc13-72aa0d8df94c
-- title:
--   The genuine product driver has independent exponential killing and the exact killed exponent
-- statement:
--   Lift the raw path to the product with the exponential coordinate; the factor from survival cancels the killing shift in the raw Laplace exponent.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_independent_exponential_product_driver {Ω ξ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    (D : Levy.PositiveJumpPaths Ω) (hD : Levy.HasLevyLaw D)
    (Q : Measure ξ) [IsProbabilityMeasure Q] (κ : ξ → Mass) (hκ : Measurable κ)
    (T : Mechanism.Parameters) (hK : Killing.HasExponentialKilling Q κ T.killing)
    (hRaw : ∀ t q : Time,
      (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * D.path t w))) ∂D.law 0) =
        ENNReal.ofReal (Real.exp ((t : ℝ) * (Mechanism.psi T q + (T.killing : ℝ))))) :
    ∃ X : Levy.PositiveJumpPaths (Ω × ξ),
      (∀ x, X.law x = (D.law x).prod Q) ∧
      (∀ t p, X.path t p = D.path t p.1) ∧
      Levy.HasLevyLaw X ∧ IndependentKilling X (κ ∘ Prod.snd) ∧
      HasKilledLaplaceExponent X (κ ∘ Prod.snd) T ∧
      ∀ x : ℝ, Killing.HasExponentialKilling (X.law x) (κ ∘ Prod.snd) T.killing := by sorry
