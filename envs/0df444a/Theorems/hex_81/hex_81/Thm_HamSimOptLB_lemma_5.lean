-- Prove2me | Theorems.hex_81.hex_81.Thm_HamSimOptLB_lemma_5
-- name    : HamSimOptLB.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:51.005911+00:00
-- url     : https://prove2.me/theorems/818149be-6e8d-565c-8c79-09b752da3a79
-- title:
--   Lemma 5 — optimal split: $\sum_{j>K^*}a_j^2\le\epsilon$ and, if $K^*>0$, $\epsilon\le a_{K^*}^2+2a_{K^*}\lambda_{K^*}$
-- statement:
--   Let $a_1\ge a_2\ge\dots\ge a_L>0$, $\epsilon>0$ and $K^*\in\operatorname{argmin}_{0\le K\le L}(K+\lambda_K^2/\epsilon)$, with $\lambda_K=\sum_{j>K}a_j$. Then
--   $$\sum_{j>K^*}a_j^2\le\epsilon\qquad\text{and, if }K^*>0,\qquad \epsilon\le a_{K^*}^2+2a_{K^*}\lambda_{K^*}.$$
--
--   Differences from the source:
--   - generalization: Appendix B standing range π/2 ≥ a_1 ≥ … ≥ a_L > 0 (L ≥ 1) → a antitone and positive, no upper bound π/2, every L : ℕ (L = 0 included); reason: the proof (B16)-(B18) uses only monotonicity and nonnegativity; at L = 0, K* = 0 and both clauses are trivial; with a_1 ≤ π/2 and L ≥ 1 it is the printed lemma
--   - encoding: ϵ (no explicit range in the lemma; ϵ ∈ (0, ϵ0) in Appendices C-D) → hypothesis 0 < ϵ; reason: λ_K²/ϵ is undefined at ϵ = 0; only undefined cases are excluded
--   - encoding: if K* > 0, a_{K*} (1-based) → ∀ i : Fin L, i.val + 1 = Kstar → ϵ ≤ a i ^ 2 + 2 * a i * tailMass a Kstar; reason: for 0 < K* ≤ L the unique such 0-based i is K* − 1; for K* = 0 the clause is vacuous as in the source
--   - encoding: 1-based coefficients a_1, …, a_L and λ_K = Σ_{j>K} a_j → a : Fin L → ℝ (0-based, a_j = a ⟨j−1, _⟩), tailMass a K = Σ over 0-based i ≥ K; reason: Lean convention; same values
--   - encoding: K* ∈ argmin_{0≤K≤L}(K + λ_K²/ϵ) → IsSplitArgmin a ϵ Kstar (Kstar ≤ L and minimal among K ≤ L); reason: same set; every minimiser is quantified
-- source:
--   A. Zlokapa, R. R. Allen, A. W. Harrow, Optimal Lower Bounds for Hamiltonian Simulation, arXiv:2607.19852v1, Lemma 5, p. 10

import Mathlib
import Definitions.hex_71.hex_61.Def_HamSimOptLB_Basic

namespace HamSimOptLB

/-- **Lemma 5** (Optimal deterministic-randomized split; arXiv:2607.19852v1, Lemma 5, p. 10).
Let `a_1 ≥ a_2 ≥ ⋯ ≥ a_L > 0` (0-based: `a` antitone and positive), `ϵ > 0` and
`K* ∈ argmin_{0≤K≤L}(K + λ_K²/ϵ)`. Then `∑_{j>K*} a_j² ≤ ϵ` and, if `K* > 0`,
`ϵ ≤ a_{K*}² + 2 a_{K*} λ_{K*}`. The 1-based `a_{K*}` is `a i` for the 0-based index `i` with
`i + 1 = K*`, and `∑_{j>K*}` is the sum over the 0-based indices `i ≥ K*`. -/
theorem lemma_5 (L : ℕ) (a : Fin L → ℝ) (ha : Antitone a) (hpos : ∀ i, 0 < a i)
    (ϵ : ℝ) (hϵ : 0 < ϵ) (Kstar : ℕ) (hK : IsSplitArgmin a ϵ Kstar) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin L => Kstar ≤ i.val), a i ^ 2 ≤ ϵ) ∧
      ∀ i : Fin L, i.val + 1 = Kstar → ϵ ≤ a i ^ 2 + 2 * a i * tailMass a Kstar := by sorry

end HamSimOptLB
