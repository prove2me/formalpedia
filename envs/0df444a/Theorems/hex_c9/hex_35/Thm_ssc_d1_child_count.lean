-- Prove2me | Theorems.hex_c9.hex_35.Thm_ssc_d1_child_count
-- name    : ssc_d1_child_count
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:26.415741+00:00
-- url     : https://prove2.me/theorems/c9356fa6-e2fe-57e6-9d13-90a4beba13e8
-- title:
--   The actual sum over child products has exponentially few mode tuples
-- statement:
--   For the exact exponent tuples in the grouped contraction, encode every tuple below precision p injectively by a bounded vector over the actual source-target modes. If each positive weight occurs at most g times, the number of terms in the recursive sum is bounded by exp((1+zeta(2)) times the square root of gp), independently of the polynomial supports.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Sections D.4.5–D.4.6, counting the terms in the grouped contraction. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c5.hex_25.Def_SscModes
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

theorem ssc_d1_child_count {R : Type} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ} {m : Fin r → Fin r → ℕ}
    (P : Ssc.D1.Rows (R := R) b m) (n g p : ℕ) (hg : 0 < g) (hp : 0 < p)
    (tier : ∀ t s, Fin (m t s) → Fin n)
    (multiplicity : ∀ j, (Finset.univ.filter (fun z : Σ t, Ssc.D1.Incoming m t =>
      tier z.1 z.2.1 z.2.2 = j)).card ≤ g) :
    (((Finset.univ.filter (fun β : Ssc.D1.Tuple P =>
      Ssc.D1.tupleWeight (fun t s z => (tier t s z).val+1) β < p)).card : ℕ) : ℝ) ≤
      Real.exp ((1 + ∑' h : ℕ, 1/((h:ℝ)+1)^2) * Real.sqrt ((g:ℝ)*p)) := by sorry
