-- Prove2me | Theorems.hex_8d.hex_0f.Thm_Kyprianou_Ch06_WorkerC3_commonCountApproxProportional
-- name    : Kyprianou.Ch06.WorkerC3.commonCountApproxProportional
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T04:57:44.352799+00:00
-- url     : https://prove2.me/theorems/8d0f9ceb-cbab-5d26-b382-8fcb68ef5b05
-- title:
--   Common count approximants imply deterministic proportionality at two horizons
-- statement:
--   Two integrable random quantities with positive means, and a second pair of integrable random quantities, are approximated in L1 by the same deterministic coefficients times two common counts. If these approximations are possible to arbitrary accuracy, the second pair is proportional with ratio given by the first pair of means.
-- source:
--   Kyprianou (2006), Chapter 6, Theorems 6.7 and 6.8, common mesh uniqueness argument.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.commonCountApproxProportional {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U V Y Z : Ω → ℝ)
    (hU : Integrable U P) (hV : Integrable V P)
    (hY : Integrable Y P) (hZ : Integrable Z P)
    (ha : 0 < ∫ w, U w ∂P)
    (hb : 0 < ∫ w, V w ∂P)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, ∃ N M : Ω → ℝ,
      Integrable N P ∧ Integrable M P ∧
      (∀ᵐ w ∂P, 0 ≤ a * M w ∧ 0 ≤ b * M w) ∧
      (∫ w, |a * N w - U w| ∂P) < ε ∧
      (∫ w, |b * N w - V w| ∂P) < ε ∧
      (∫ w, |a * M w - Y w| ∂P) < ε ∧
      (∫ w, |b * M w - Z w| ∂P) < ε) :
    ∀ᵐ w ∂P, Z w = ((∫ w, V w ∂P) / (∫ w, U w ∂P)) * Y w := by
  sorry
