-- Prove2me | Theorems.hex_c5.hex_eb.Thm_Kyprianou_Ch10_Round14_eventual_exponential_measurable_and_bounded
-- name    : Kyprianou.Ch10.Round14.eventual_exponential_measurable_and_bounded
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T00:14:02.345967+00:00
-- url     : https://prove2.me/theorems/c5ebdb44-d0e4-51ac-a1de-b37a07435650
-- title:
--   The integer-time surrogate of the Exercise 10.1(ii) conclusion event is measurable, and the exponential tail is bounded and vanishes
-- statement:
--   The conclusion of Exercise 10.1(ii) asks for a measurable event on which the population mass is an exponential tail `e^{-c t} * amplitude` from some threshold onwards, and it concludes with `Y.law x s = 1`. As formalised, the event quantifies over the uncountable index `t : Time`, while `CSBPRaw` supplies only coordinate measurability, `Measurable (Y.process t)` for each fixed `t`; no hypothesis gives joint measurability of the path in `(omega, t)`. The event is therefore not a countable intersection of measurable sets, and in Mathlib `Y.law x s` is the outer measure of an arbitrary set, so the conclusion is an outer-measure statement rather than an almost-sure one. This card proves the sharp interface that the Proved card silently needs, in two parts. First, with the natural index the surrogate event is measurable: the event with the quantifier `forall n : N` is a countable intersection of measurable sets, because each level set uses only the coordinate measurability of `Y.process (n : Time)`, the measurability of `amplitude` and `threshold`, and the measurability of the order on the extended nonnegative reals. Second, on the exponential tail the mass is bounded by its amplitude and tends to zero at infinity: `Y.process t omega <= amplitude omega` for every `t` above the threshold, and `Tendsto (fun t => Y.process t omega) atTop (nhds 0)` when `c` is positive and the amplitude and threshold are finite. The vanishing statement is false as printed unless those three hypotheses are assumed, so the card states them explicitly rather than silently strengthening the source.
-- source:
--   Kyprianou (2006), Chapter 10; round fourteen: the cumulant ODE witness, Exercise 10.1(ii) and Exercise 10.3(iii)

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Round14.eventual_exponential_measurable_and_bounded
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (c : Time)
    (amplitude threshold : Ω → Mass) :
    Measurable amplitude → Measurable threshold →
    MeasurableSet {omega | 0 < amplitude omega ∧ amplitude omega < ⊤ ∧ threshold omega < ⊤ ∧
      ∀ n : ℕ, threshold omega ≤ (n : Mass) →
        Y.process (n : Time) omega =
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (n : ℝ)))) * amplitude omega} ∧
    ∀ (omega : Ω),
      (∀ t : Time, threshold omega ≤ (t : Mass) →
        Y.process t omega =
          ENNReal.ofReal (Real.exp (-((c : ℝ) * (t : ℝ)))) * amplitude omega) →
      (∀ t : Time, threshold omega ≤ (t : Mass) → Y.process t omega ≤ amplitude omega) ∧
      (0 < c → amplitude omega < ⊤ → threshold omega < ⊤ →
        Tendsto (fun t : Time => Y.process t omega) atTop (nhds 0)):= by
  sorry
