-- Prove2me | Theorems.hex_5a.hex_ae.Thm_AvramDividend_Classical_avram_a77_original_simpleFunc_physical_mark_fibre_exact
-- name    : AvramDividend.Classical.avram_a77_original_simpleFunc_physical_mark_fibre_exact
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-22T22:52:25.720934+00:00
-- url     : https://prove2.me/theorems/5aaebfc3-dee5-4b3c-a749-c26088127033
-- title:
--   Original finite-range negative-mark SimpleFunc fibre sums reproduce physical marked counts and exact Lévy rate integrals
-- statement:
--   For every original source physical finite-activity Lévy process X and any nonpositive finite-range Borel simple function q_n on jump marks, choose jointly over countably many n finitely indexed physical negative-mark Poisson count representatives of each simple-function fibre. Construct measurable f_n, nonpositive almost surely, whose value is exactly the finite sum over the original actual nonzero jump times S of q_n(delta X_u), simultaneously for all n and every correct S. Construct r_n exactly equal to t times the original Lévy intensity integral exp(q_n)-1 and the corresponding finite disjoint negative Borel fibre intensity sum. The proof must use original physical jump-count a26 and source finite support and exact Borel Poisson law; no artificial independent marked process, and no pointwise limit assumptions or conclusion.
-- source:
--   Actual original Avram source physical mark reconstruction db0a17f3, parent source family 4c557e90, cc5c4242, 5b48325d, 8bbaf3a8, a77 f4b58008. This isolates only physical finite Borel fibre identities; generic finite-source mark sum pointwise convergence proven separately.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Topology
noncomputable section

theorem AvramDividend.Classical.avram_a77_original_simpleFunc_physical_mark_fibre_exact
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hFinite : X.ν (Iio (0 : ℝ)) ≠ ⊤)
    (t : ℝ≥0) (θ : ℝ) (hθ : 0 ≤ θ)
    (J : Ω → ℝ) (hJMeas : Measurable J)
    (hJEq : J =ᵐ[P] fun ω =>
      ∑' u : ℝ≥0,
        if 0 < u ∧ u ≤ t then
          X.X u ω - Function.leftLim (fun z : ℝ≥0 => X.X z ω) u
        else 0)
    (hSupport :
      ∀ᵐ ω ∂P, ∃ S : Finset ℝ≥0,
        (∀ u, u ∈ S ↔ 0 < u ∧ u ≤ t ∧
          X.X u ω - Function.leftLim (fun z : ℝ≥0 => X.X z ω) u ≠ 0) ∧
        J ω = ∑ u ∈ S,
          (X.X u ω - Function.leftLim (fun z : ℝ≥0 => X.X z ω) u))
    (hCountLaw : ∀ (B : Set ℝ), MeasurableSet B →
      B ⊆ Iio (0 : ℝ) →
      (let N : Ω → ℝ≥0∞ := fun ω =>
        ((Measure.count.restrict {u : ℝ≥0 |
          0 < u ∧ X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u,
            X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
            (Ioc 0 t ×ˢ B)
       ∃ (K : Ω → ℕ) (r : ℝ≥0),
         Measurable K ∧ HasLaw K (poissonMeasure r) P ∧
         (∀ᵐ ω ∂P, (K ω : ℝ) = (N ω).toReal) ∧
         (r : ℝ) = ((t : ℝ≥0∞) * X.ν B).toReal))
    (q : ℕ → SimpleFunc ℝ ℝ)
    (hNonpos : ∀ n y, q n y ≤ 0)
    :
    ∃ (f : ℕ → Ω → ℝ) (r : ℕ → ℝ),
      (∀ n, Measurable (f n)) ∧
      (∀ᵐ ω ∂P, ∀ n, f n ω ≤ 0) ∧
      (∀ᵐ ω ∂P, ∀ (n : ℕ) (S : Finset ℝ≥0),
        (∀ u, u ∈ S ↔ 0 < u ∧ u ≤ t ∧
          X.X u ω - Function.leftLim (fun z : ℝ≥0 => X.X z ω) u ≠ 0) →
        f n ω = ∑ u ∈ S,
          q n (X.X u ω -
            Function.leftLim (fun z : ℝ≥0 => X.X z ω) u)) ∧
      (∀ n, r n = (t : ℝ) *
        (∫ y in Iio (0 : ℝ), Real.exp (q n y) - 1 ∂X.ν)) ∧
      ∀ n : ℕ, ∃ (k : ℕ) (B : Fin k → Set ℝ) (a : Fin k → ℝ),
        (∀ i, MeasurableSet (B i)) ∧
        (∀ i, B i ⊆ Iio (0 : ℝ)) ∧
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
        (∀ᵐ ω ∂P, f n ω =
          ∑ i : Fin k, a i *
            (((Measure.count.restrict {u : ℝ≥0 |
                0 < u ∧ X.X u ω -
                  Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
                (fun u : ℝ≥0 => (u,
                  X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))) (Ioc 0 t ×ˢ B i)).toReal) ∧
        r n = ∑ i : Fin k,
          (((t : ℝ≥0∞) * X.ν (B i)).toReal) *
            (Real.exp (a i) - 1) := by sorry
