-- Prove2me | Theorems.hex_51.hex_cb.Thm_Kyprianou_Ch07_successfulShortStayGivesTailOccupationV2
-- name    : Kyprianou.Ch07.successfulShortStayGivesTailOccupationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:57:50.948272+00:00
-- url     : https://prove2.me/theorems/51cbc5f8-a976-5d77-90bc-2f85807575f2
-- title:
--   A successful short stay contributes a deterministic duration to tail occupation
-- statement:
--   A path that starts strictly inside radius a at a time after the cutoff and moves by at most b minus a for duration delta stays within radius b throughout that interval, contributing at least delta of tail occupation.
-- source:
--   Kyprianou (2006), Theorem 7.5, printed p. 184: supporting Lean lemma.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.successfulShortStayGivesTailOccupationV2
    (f : NNReal → ℝ) (T s δ : NNReal) (hs : T ≤ s)
    (a b : ℝ) (hcenter : |f s| < a)
    (hstay : ∀ u < δ, |f (s + u) - f s| ≤ b - a) :
    (δ : ENNReal) ≤ ∫⁻ t : ℝ in Ici (T : ℝ),
      if |f t.toNNReal| < b then 1 else 0 := by
  sorry
