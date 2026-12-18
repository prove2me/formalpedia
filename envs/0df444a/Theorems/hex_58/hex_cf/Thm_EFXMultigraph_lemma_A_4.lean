-- Prove2me | Theorems.hex_58.hex_cf.Thm_EFXMultigraph_lemma_A_4
-- name    : EFXMultigraph.lemma_A_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:21.829007+00:00
-- url     : https://prove2.me/theorems/58cf3686-eeac-592f-9805-bf1d9c9c0eb1
-- title:
--   Lemma A.4 — min/max/imbalance comparison of two two-way partitions under a cancelable valuation
-- statement:
--   Lemma A.4 (arXiv:2606.18665v1, p. 30). Let $v$ be cancelable and $(A_1,A_2)$, $(B_1,B_2)$ partitions of a set $S$ of goods. (1) If $\min(v(B_1),v(B_2))<\min(v(A_1),v(A_2))$ then $\max(v(A_1),v(A_2))\le\max(v(B_1),v(B_2))$. (2) If $|v(B_1)-v(B_2)|\le|v(A_1)-v(A_2)|$ then $\min(v(A_1),v(A_2))\le\min(v(B_1),v(B_2))$ and $\max(v(A_1),v(A_2))\ge\max(v(B_1),v(B_2))$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2606.18665v1, Lemma A.4, p. 30 (PDF 30)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma A.4 (arXiv:2606.18665v1, p. 30). If `v` is cancelable and `(A_1, A_2)`, `(B_1, B_2)` are
two partitions of a set of goods `S`, then
1. `min(v(B_1), v(B_2)) < min(v(A_1), v(A_2))` implies `max(v(A_1), v(A_2)) ≤ max(v(B_1), v(B_2))`;
2. `|v(B_1) − v(B_2)| ≤ |v(A_1) − v(A_2)|` implies `min(v(A_1), v(A_2)) ≤ min(v(B_1), v(B_2))` and
   `max(v(A_1), v(A_2)) ≥ max(v(B_1), v(B_2))`. -/
theorem lemma_A_4 {m : ℕ} (v : Finset (Fin m) → ℝ) (hnn : IsNonnegValuation v)
    (hmono : IsMonotoneValuation v) (hcanc : IsCancelable v) (S A₁ A₂ B₁ B₂ : Finset (Fin m))
    (hA : Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = S) (hB : Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = S) :
    (min (v B₁) (v B₂) < min (v A₁) (v A₂) → max (v A₁) (v A₂) ≤ max (v B₁) (v B₂)) ∧
    (|v B₁ - v B₂| ≤ |v A₁ - v A₂| →
      min (v A₁) (v A₂) ≤ min (v B₁) (v B₂) ∧ max (v B₁) (v B₂) ≤ max (v A₁) (v A₂)) := by sorry

end EFXMultigraph
