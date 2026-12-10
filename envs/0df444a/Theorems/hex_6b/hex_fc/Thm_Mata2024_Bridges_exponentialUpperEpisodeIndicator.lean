-- Prove2me | Theorems.hex_6b.hex_fc.Thm_Mata2024_Bridges_exponentialUpperEpisodeIndicator
-- name    : Mata2024.Bridges.exponentialUpperEpisodeIndicator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:48:38.5845+00:00
-- url     : https://prove2.me/theorems/6bfc23b2-3428-52c1-a911-d6a84b560813
-- title:
--   exponentialUpperEpisodeIndicator
-- statement:
--   Construct the measurable indicator of the current upper episode and prove that its episode gates are disjoint.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section
open scoped Classical

theorem Mata2024.Bridges.exponentialUpperEpisodeIndicator {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (q : ℝ) (hq : 0<q)
    (A B : ℕ→Ω→WithTop ℝ≥0)
    (hmA : ∀ n,Measurable (fun ω => (A n ω:ℝ≥0∞)))
    (hmB : ∀ n,Measurable (fun ω => (B n ω:ℝ≥0∞)))
    (hAF : ∀ᵐ ω ∂P, (∀ n, A n ω ≤ B n ω ∧ B n ω ≤ A (n+1) ω) ∧
      ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, (t:WithTop ℝ≥0) < A n ω ∧ (t:WithTop ℝ≥0) < B n ω) :
    let N (E : ℕ→Ω→WithTop ℝ≥0) (z : Ω×ℝ) :=
      ∑' n, @ite ℝ≥0∞ ((E n z.1:ℝ≥0∞) ≤ (z.2.toNNReal:ℝ≥0∞))
        (LinearOrder.toDecidableLE (α:=ℝ≥0∞) (E n z.1) (z.2.toNNReal:ℝ≥0∞)) 1 0
    let S (n : ℕ) : Set (Ω×ℝ) := {z | A n z.1≤(z.2.toNNReal:WithTop ℝ≥0) ∧
      (z.2.toNNReal:WithTop ℝ≥0)<B n z.1}
    let m (z : Ω×ℝ) : ℝ := (⋃ n,S n).indicator 1 z
    (∀ n,MeasurableSet (S n)) ∧ Measurable m ∧ (∀ z,m z=0 ∨ m z=1) ∧
      (∀ᵐ z ∂P.prod (expMeasure q), (N A z).toReal-(N B z).toReal=m z) ∧
      (∀ᵐ z ∂P.prod (expMeasure q), ∀ i j,z∈S i → z∈S j → i=j) := by sorry
