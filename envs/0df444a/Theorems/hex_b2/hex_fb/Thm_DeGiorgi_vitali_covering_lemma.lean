-- Prove2me | Theorems.hex_b2.hex_fb.Thm_DeGiorgi_vitali_covering_lemma
-- name    : DeGiorgi.vitali_covering_lemma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:14:13.679801+00:00
-- url     : https://prove2.me/theorems/b2fb6f0b-f2cb-5d3a-9ed8-d6fe545f8a87
-- title:
--   De Giorgi: vitali covering lemma
-- statement:
--   Vitali covering lemma (5r-covering): from any family of balls, one can extract a
--   disjoint subfamily such that the 5× enlargements cover the union, and every original
--   ball meets a selected ball of at least half its radius.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean#L437-L487
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean#L437-L487

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.vitali_covering_lemma
    {ι : Type*} {x : ι → E} {r : ι → ℝ}
    (hr_pos : ∀ i, 0 < r i)
    (hr_bdd : BddAbove (Set.range r))
    (hfin : (⋃ i, Metric.ball (x i) (r i)).Nonempty) :
    ∃ S : Set ι, S.Countable ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        Disjoint (Metric.ball (x i) (r i)) (Metric.ball (x j) (r j))) ∧
      (∀ i, ∃ j ∈ S,
        (Metric.ball (x i) (r i) ∩ Metric.ball (x j) (r j)).Nonempty ∧ r i ≤ 2 * r j) ∧
      (⋃ i, Metric.ball (x i) (r i)) ⊆ ⋃ i ∈ S, Metric.ball (x i) (5 * r i) := by sorry
