-- Prove2me | Theorems.hex_65.hex_93.Thm_Kyprianou_Ch08_StageB_zeroClockFromEarlySignOscillation
-- name    : Kyprianou.Ch08.StageB.zeroClockFromEarlySignOscillation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:16:40.552842+00:00
-- url     : https://prove2.me/theorems/659375a6-c178-5f9a-bf98-411917e2fb70
-- title:
--   Arbitrarily early two-sided sign oscillation forces zero point-return clock
-- statement:
--   A right-continuous path with left limits and no upward jumps has positive-time zeros arbitrarily close to zero whenever strictly negative and positive observations occur arbitrarily close to zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.zeroClockFromEarlySignOscillation (f ell : ℝ≥0 → ℝ)
    (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (ell t)))
    (hNoPos : ∀ t, 0 < t → f t ≤ ell t)
    (hNeg : ∀ e : ℝ≥0, 0 < e → ∃ t : ℝ≥0, 0 < t ∧ t < e ∧ f t < 0)
    (hPos : ∀ e : ℝ≥0, 0 < e → ∃ t : ℝ≥0, 0 < t ∧ t < e ∧ 0 < f t) :
    sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ f u = 0} = (0 : WithTop ℝ≥0) := by sorry
