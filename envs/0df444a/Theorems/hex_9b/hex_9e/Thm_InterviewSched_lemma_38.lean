-- Prove2me | Theorems.hex_9b.hex_9e.Thm_InterviewSched_lemma_38
-- name    : InterviewSched.lemma_38
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:38.724094+00:00
-- url     : https://prove2.me/theorems/9b9edf5c-f740-523a-bd38-ac504bac03bf
-- title:
--   Lemma 38 — m ≥ n + ⌈10 log₂ n⌉ − 1 and k-eventual-happiness (k = ⌈10 log₂ n⌉) ⇒ a_i never interviews p_j with j ≥ k + i; hence p_j with j ≥ n + k is never…
-- statement:
--   Lemma 38 (arXiv:2602.20358v2, p. 37). Bilaterally ex-ante equivalent, `m ≥ n + ⌈10 log₂ n⌉ − 1`, and k-eventual happiness for applicants with `k = ⌈10 log₂ n⌉`. Then applicant `a_i` never interviews a position `p_j` with `j ≥ k + i`, and no position `p_j` with `j ≥ n + k` is ever interviewed (1-based indices; in 0-based `Fin` indices the same inequalities read `j < k + i` and `j + 1 < n + k`).
--
--   Differences from the source:
--   - encoding: 1-based indices i, j → 0-based Fin indices; "j ≥ k + i" excluded becomes j < k + i, "j ≥ n + k" excluded becomes j + 1 < n + k; reason: the same inequalities after shifting both indices by one
-- source:
--   arXiv:2602.20358v2, Lemma 38, p. 37 (PDF 37)

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace InterviewSched

/-- Lemma 38 (p. 37). Bilaterally ex-ante equivalent, `m ≥ n + ⌈10 log₂ n⌉ − 1`, and k-eventual
happiness for applicants with `k = ⌈10 log₂ n⌉`. Then applicant `a_i` never interviews a position
`p_j` with `j ≥ k + i`, and no position `p_j` with `j ≥ n + k` is ever interviewed (1-based indices;
in 0-based `Fin` indices the same inequalities read `j < k + i` and `j + 1 < n + k`). -/
theorem lemma_38 {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hm : n + kLog n ≤ m + 1)
    (ω : ValueTable n m) (hD : Alg1HappyApplicants I ω (kLog n)) :
    (∀ (i : Fin n) (j : Fin m), (i, j) ∈ (alg1 I ω).Z → j.val < kLog n + i.val) ∧
      (∀ (i : Fin n) (j : Fin m), (i, j) ∈ (alg1 I ω).Z → j.val + 1 < n + kLog n) := by sorry

end InterviewSched
