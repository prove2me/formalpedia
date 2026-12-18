-- Prove2me | Theorems.hex_63.hex_54.Thm_InterviewSched_lemma_8
-- name    : InterviewSched.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:11.319757+00:00
-- url     : https://prove2.me/theorems/6354e7fa-4bc2-55ea-83ed-e95b1abd4e2f
-- title:
--   Lemma 8 — Non-k-bad ⇒ at most k²(k − 1) interviews from iteration t0 on.
-- statement:
--   Lemma 8 (arXiv:2602.20358v2, p. 12). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`. If the realization is not k-bad, the number of interviews in iterations `t ≥ t₀` (iteration `t₀` included) is at most `k²(k − 1)`.
--
--   Differences from the source:
--   - reading: the after-t₀ analysis "assume[s] that n + k − 1 > m" (Remark, p. 25) and m ≥ n (Section A.3) → hypotheses n ≤ m, m + 1 < n + k and 1 ≤ k; reason: standing assumptions of Section A.3.3 copied into the statement, not new premises; k ∈ ℕ with the paper's k ≥ 1
--   - reading: "the number of interviews after iteration t₀" → interviews in iterations t ≥ t₀ (iteration t₀ included); reason: the proof counts "from t₀ (including)" (Lemma 26, 27)
-- source:
--   arXiv:2602.20358v2, Lemma 8, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 8 (p. 12). Bilaterally ex-ante equivalent, `n ≤ m < n + k − 1`. If the realization is not
k-bad, the number of interviews in iterations `t ≥ t₀` (iteration `t₀` included) is at most
`k²(k − 1)`. -/
theorem lemma_8 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hmk : m + 1 < n + k) (ω : ValueTable n m) (hgood : ¬ Alg1KBad I ω k) :
    alg1InterviewsFromT0 I ω k ≤ k ^ 2 * (k - 1) := by sorry

end InterviewSched
