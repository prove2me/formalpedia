-- Prove2me | Theorems.hex_d1.hex_06.Thm_Kyprianou_Ch05_positiveContinuityBracketV1
-- name    : Kyprianou.Ch05.positiveContinuityBracketV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:49:55.604829+00:00
-- url     : https://prove2.me/theorems/d1061631-858d-4f55-a2cd-3ae1ce6526c3
-- title:
--   Small-oscillation positive interval around a point
-- statement:
--   Small-oscillation positive interval around a point
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveContinuityBracketV1 (g : Real → Real) (hg : ContinuousOn g (Ioi 0)) (x e : Real)
    (hx : 0 < x) (he : 0 < e) :
    ∃ a b : Real, 0 < a ∧ 0 < b ∧ a < x ∧ x < b ∧
      ∀ y ∈ Ioo a b, |g a-g y| < e ∧ |g b-g y| < e := by sorry
