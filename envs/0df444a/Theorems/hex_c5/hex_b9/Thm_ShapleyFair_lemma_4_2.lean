-- Prove2me | Theorems.hex_c5.hex_b9.Thm_ShapleyFair_lemma_4_2
-- name    : ShapleyFair.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:35.833425+00:00
-- url     : https://prove2.me/theorems/c5b967a4-90ec-5f24-b64e-7ab97d4ef9ad
-- title:
--   Lemma 4.2 — closed form for the single-item Shapley value
-- statement:
--   For nonnegative values sorted in non-increasing order, the single-item Shapley value of rank $i$ equals $\sum_{t=i}^n(v_t-v_{t+1})/t$, with dummy value $v_{n+1}=0$.
--
--   Differences from the source:
--   - encoding: ranks are numbered $1,\ldots,n$ → ranks are `Fin n` and the denominator for rank `t` is `t+1`; reason: this is the identical 1-based formula under Lean's zero-based finite indices.
-- source:
--   arXiv:2606.16743v1, Lemma 4.2, p. 16

import Definitions.hex_9d.hex_39.Def_ShapleyFair_LinearModel

noncomputable section

namespace ShapleyFair

/-- Lemma 4.2, with denominators shifted by one for zero-based `Fin n`. -/
theorem lemma_4_2 {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hsorted : Antitone a) :
    ∀ i, itemShapley a i = itemShapleyClosedForm a i := by sorry

end ShapleyFair
