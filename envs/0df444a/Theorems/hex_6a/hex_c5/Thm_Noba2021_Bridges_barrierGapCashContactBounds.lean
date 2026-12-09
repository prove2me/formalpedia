-- Prove2me | Theorems.hex_6a.hex_c5.Thm_Noba2021_Bridges_barrierGapCashContactBounds
-- name    : Noba2021.Bridges.barrierGapCashContactBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:43:27.976306+00:00
-- url     : https://prove2.me/theorems/6ac54dac-0e8d-50cd-b217-3527ff88496c
-- title:
--   Paired barrier cash mass from reserve-gap contacts
-- statement:
--   A wide reserve contact pins the paired gap to an endpoint. Its change gives at least the width increment in active cash between opposite contacts; when inactive cash stays fixed, the other cash increment is at most that width.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.barrierGapCashContactBounds (a b : ℝ) (Y Z : ℝ → ℝ) (L R : StieltjesFunction ℝ)
    (hG : ∀ t, Z t-Y t=L t-R t)
    (hY : ∀ t, Y t ∈ Icc 0 a) (hZ : ∀ t, Z t ∈ Icc 0 b)
    (hO : ∀ t, Z t-Y t ∈ Icc 0 (b-a)) :
    (∀ s t, s ≤ t → Z s=0 → Z t=b → ENNReal.ofReal (b-a) ≤ L.measure (Ioc s t)) ∧
    (∀ s t, s ≤ t → Z s=b → Z t=0 → ENNReal.ofReal (b-a) ≤ R.measure (Ioc s t)) ∧
    (∀ s t, s ≤ t → R t=R s → L.measure (Ioc s t) ≤ ENNReal.ofReal (b-a)) ∧
    (∀ s t, s ≤ t → L t=L s → R.measure (Ioc s t) ≤ ENNReal.ofReal (b-a)) := by sorry
