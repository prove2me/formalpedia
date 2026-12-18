-- Prove2me | Theorems.hex_74.hex_f7.Thm_AuctionsExperiments_lemma_A_1
-- name    : AuctionsExperiments.lemma_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:56.777924+00:00
-- url     : https://prove2.me/theorems/74f7db3e-b5d0-5f75-b577-fc37fd8269a5
-- title:
--   Lemma A.1 — Σα′p/Σαp is decreasing on (0,1) under the cross-ratio condition
-- statement:
--   Let $\alpha,\alpha'\in\mathbb R^n_+$ be nonzero with $\alpha'_j\alpha_i\ge\alpha'_i\alpha_j$ for all ranks $i<j$, and let $p_i(x)=\phi_i(x)/\sum_j\phi_j(x)$ with $\phi_i(x)=\frac{n!}{(n-i)!(i-1)!}x^{n-i}(1-x)^{i-1}$. Then $x\mapsto\sum_i\alpha'_ip_i(x)\big/\sum_i\alpha_ip_i(x)$ is (weakly) decreasing on $(0,1)$.
--
--   Differences from the source:
--   - encoding: ranks i = 1, …, n → ranks are Fin n, counted from 0 (Lean rank i = paper rank i + 1); reason: indexing convention only
-- source:
--   arXiv:2609.21168v1, Lemma A.1, p. 28

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Lemma A.1 (arXiv:2609.21168v1, p. 28). For nonzero `α, α' ∈ ℝ^n_+` with
`α'_j α_i ≥ α'_i α_j` for all ranks `i < j`, the ratio `Σ_i α'_i p_i(x) / Σ_i α_i p_i(x)` is
(weakly) decreasing in `x ∈ (0, 1)`. -/
theorem lemma_A_1 (n : ℕ) (α α' : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) (hα' : ∀ i, 0 ≤ α' i)
    (hα0 : α ≠ 0) (hα'0 : α' ≠ 0) (hcross : ∀ i j : Fin n, i < j → α' i * α j ≤ α' j * α i) :
    AntitoneOn (fun x => (∑ i, α' i * rankProb n i x) / (∑ i, α i * rankProb n i x))
      (Ioo 0 1) := by sorry

end AuctionsExperiments
