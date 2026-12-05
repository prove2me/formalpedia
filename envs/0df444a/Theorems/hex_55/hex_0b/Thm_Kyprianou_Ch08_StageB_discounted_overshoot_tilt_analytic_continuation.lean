-- Prove2me | Theorems.hex_55.hex_0b.Thm_Kyprianou_Ch08_StageB_discounted_overshoot_tilt_analytic_continuation
-- name    : Kyprianou.Ch08.StageB.discounted_overshoot_tilt_analytic_continuation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:41:37.708744+00:00
-- url     : https://prove2.me/theorems/550bd66d-fd9e-557e-9dfc-cdb9aaa79b28
-- title:
--   Analytic continuation in the overshoot tilt
-- statement:
--   A stopped exponential overshoot identity known at positive tilts below the relevant root continues across all positive tilts after clearing its root denominator, provided the transform, exponent and tilted compact scale integral are real analytic there.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology

/-- Continue the discounted overshoot identity in the tilt (not the
    calendar discount). Clearing the root denominator removes its pole
    before the real-analytic identity theorem is applied. -/

theorem Kyprianou.Ch08.StageB.discounted_overshoot_tilt_analytic_continuation (L ψ I : ℝ → ℝ) (p φ x W : ℝ) (hφ : 0 < φ)
    (hL : AnalyticOnNhd ℝ L (Ioi 0)) (hψ : AnalyticOnNhd ℝ ψ (Ioi 0))
    (hI : AnalyticOnNhd ℝ I (Ioi 0))
    (hBelow : ∀ c : ℝ, 0 < c → c < φ →
      L c = Real.exp (c*x) * (1 + (p-ψ c) * I c) - ((p-ψ c)/(φ-c))*W) :
    ∀ c : ℝ, 0 < c → (φ-c) * (L c - Real.exp (c*x) * (1 + (p-ψ c)*I c)) + (p-ψ c)*W = 0 := by sorry
