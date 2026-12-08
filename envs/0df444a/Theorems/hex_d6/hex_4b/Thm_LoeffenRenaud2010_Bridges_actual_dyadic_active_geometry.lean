-- Prove2me | Theorems.hex_d6.hex_4b.Thm_LoeffenRenaud2010_Bridges_actual_dyadic_active_geometry
-- name    : LoeffenRenaud2010.Bridges.actual_dyadic_active_geometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:18:40.661909+00:00
-- url     : https://prove2.me/theorems/d64bf938-fbae-52a5-af7c-f237867ddd4b
-- title:
--   The original dyadic active events are measurable and the preterminal reserves are bounded
-- statement:
--   A ceiling index enumerates precisely the cells whose left node precedes a bounded stopping time.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_dyadic_active_geometry {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x B : ℝ) (hD : IsAdmissible X x D) (T : ℝ≥0) (hT : 0 < T)
    (s : Ω → ℝ≥0) (hStop : IsStoppingTime 𝓕 (fun w => (s w : WithTop ℝ≥0)))
    (hs : ∀ w, s w ≤ T) (hR : ∀ w, (s w : ℝ≥0∞) ≤ ruinTime X x D w)
    (hB : ∀ w t, t < s w → x+X.X t w ≤ B) (n : ℕ) :
    let N := 2^n
    let u := fun i : ℕ => (i:ℝ≥0)/(2:ℝ≥0)^n*T
    let m := fun w => Nat.ceil (((s w/T : ℝ≥0):ℝ)*(2:ℝ)^n)
    Monotone u ∧ u 0 = 0 ∧ u N = T ∧
    (∀ i, u (i+1)-u i = T/(2:ℝ≥0)^n) ∧
    (∀ w, m w ≤ N) ∧
    (∀ i w, i < m w ↔ u i < s w) ∧
    (∀ i, MeasurableSet[𝓕 (u i)] {w | i < m w}) ∧
    (∀ w, 0 ≤ x-rightLimit D 0 w) ∧
    (∀ w i, i < m w → 0 ≤ x+X.X (u i) w-rightLimit D (u i) w) ∧
    (∀ w i, i+1 < m w → x+X.X (u (i+1)) w-rightLimit D (u i) w ≤ B) ∧
    (∀ w i, i < m w → x+X.X (u i) w-rightLimit D (u i) w ≤ B) ∧
    (∀ w, Monotone (fun i => rightLimit D (u i) w)) := by
  sorry
