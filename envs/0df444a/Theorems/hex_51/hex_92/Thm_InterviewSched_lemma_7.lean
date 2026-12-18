-- Prove2me | Theorems.hex_51.hex_92.Thm_InterviewSched_lemma_7
-- name    : InterviewSched.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:22.85072+00:00
-- url     : https://prove2.me/theorems/5192afad-2712-5cda-bad4-a764de3a6416
-- title:
--   Lemma 7 (corrected: k ≤ m + 1 added) — E[# interviews before t0 | k-eventual-happiness for applicants] ≤ 2n.
-- statement:
--   Lemma 7 (arXiv:2602.20358v2, p. 12). Bilaterally ex-ante equivalent, `m ≥ n`, `1 ≤ k ≤ m + 1`. Conditioned on k-eventual- happiness for applicants (`D`), the expected number of interviews in iterations before `t₀` is at most `2n`, stated without division: `E[Y₁ · 1_D] ≤ 2n · Pr(D)`.
--
--   Differences from the source:
--   - reading: standing assumptions of Section A.3: bilaterally ex-ante equivalent, m ≥ n; k ∈ ℕ → hypotheses BilaterallyExAnteEquiv, n ≤ m, 1 ≤ k; reason: the section preamble (p. 23) states them; k = 0 makes Definition 3.2 unsatisfiable at t = 0
--   - reading: "when k-eventual-happiness holds …, the expected number of interviews conducted up to iteration t₀ is at most 2n" → ∫⁻_D Y dμ ≤ 2n·μ(D), D the event of k-eventual-happiness for applicants; reason: this is E[Y | D] ≤ X without a division (x/0 = 0 in Lean); the proofs use it as E[Y | D]
--   - reading: "before time t₀" / "until iteration t₀" / "from t₀ onward" → BeforeT0: iterations t < t₀ (every iteration if t₀ is undefined); FromT0: iterations t ≥ t₀; reason: Definition 3.3 (t₀ undefined when never reached) and the split Y = Y₁ + Y₂ in the proof of Lemma 36
--   - encoding: the expected number of interviews (rounds) → the lower Lebesgue integral ∫⁻ of the ℕ-valued count under the product law I.law, together with a Measurable conjunct for the count; reason: the count is bounded by nm, so for a measurable count ∫⁻ is its expectation; the conjunct rules out the lower-integral value of a non-measurable function
--   - correction: k ∈ ℕ arbitrary (no upper bound on k) → hypothesis k ≤ m + 1; reason: for k ≥ m + 2 the transition point is never reached (Definition 3.3: "if k > m … this point is never reached") and k-eventual-happiness holds vacuously, so "before t₀" is the whole run and the printed claim fails: n = m = 6, all priors U[0,1], k = 8: E[# interviews of Algorithm 1] ≈ 12.61 > 12 = 2n (Monte Carlo, 2·10⁵ runs, simulation of the Lean step function; DISPROOF.md §4); k ≤ m + 1 excludes exactly these k (k = m + 1 gives t₀ = 1); the proofs use "at least k unmatched positions before t₀" and Lemma 32 (k ≤ m)
-- source:
--   arXiv:2602.20358v2, Lemma 7, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 7 (p. 12), corrected. Bilaterally ex-ante equivalent, `m ≥ n`, `1 ≤ k ≤ m + 1`. Conditioned on k-eventual-
happiness for applicants (`D`), the expected number of interviews in iterations before `t₀` is at
most `2n`, stated without division: `E[Y₁ · 1_D] ≤ 2n · Pr(D)`. -/
theorem lemma_7 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1) :
    Measurable (fun ω => alg1InterviewsBeforeT0 I ω k) ∧ MeasurableSet {ω | Alg1HappyApplicants I ω k} ∧
      ∫⁻ ω in {ω | Alg1HappyApplicants I ω k}, (alg1InterviewsBeforeT0 I ω k : ℝ≥0∞) ∂I.law ≤
        2 * (n : ℝ≥0∞) * I.law {ω | Alg1HappyApplicants I ω k} := by sorry

end InterviewSched
