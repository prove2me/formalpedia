-- Prove2me | Theorems.hex_65.hex_12.Thm_Kyprianou_Ch05_positiveCumulativeIntervalMassLimitV1
-- name    : Kyprianou.Ch05.positiveCumulativeIntervalMassLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:34:48.544804+00:00
-- url     : https://prove2.me/theorems/65120a0d-2d88-40fc-8612-02f409e3c82a
-- title:
--   Positive cumulative mass convergence gives half-open interval mass convergence
-- statement:
--   Positive cumulative mass convergence gives half-open interval mass convergence
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveCumulativeIntervalMassLimitV1 {I : Type} (l : Filter I) (M : I → Measure Real) (R : Measure Real)
    (hfin : ∀ i b, 0 < b → M i (Icc 0 b) < ⊤)
    (hfinR : ∀ b, 0 < b → R (Icc 0 b) < ⊤)
    (h : ∀ b, 0 < b → Tendsto (fun i => (M i (Icc 0 b)).toReal) l
      (nhds (R (Icc 0 b)).toReal)) (a b : Real) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun i => (M i (Ioc a b)).toReal) l (nhds (R (Ioc a b)).toReal) := by sorry
