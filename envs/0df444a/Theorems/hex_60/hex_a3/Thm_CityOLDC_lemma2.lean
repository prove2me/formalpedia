-- Prove2me | Theorems.hex_60.hex_a3.Thm_CityOLDC_lemma2
-- name    : CityOLDC.lemma2
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:35:52.073181+00:00
-- url     : https://prove2.me/theorems/60a3c8dd-ff70-5f94-8ca8-c73ca85a5019
-- title:
--   CHR17 Lemma 2: t-wise independent indicators with high marginals
-- statement:
--   Let $X_1,\dots,X_n\in\{0,1\}$ be $t$-wise independent ($t\ge1$) with $\Pr[X_i=1]\ge1-\varepsilon$ for all $i$. Then $\big|\Pr[\forall i:X_i=1]-\prod_i\Pr[X_i=1]\big|\le2n(n^2\varepsilon)^{t-1}$.
-- source:
--   Boyle–Ishai–Pass–Wootters, Can We Access a Database Both Locally and Privately? (TCC 2017), https://eprint.iacr.org/2017/567; Canetti–Holmgren–Richelson, Towards Doubly Efficient Private Information Retrieval (TCC 2017), https://eprint.iacr.org/2017/568; Lin–Mook–Wichs, https://eprint.iacr.org/2025/552; CHR17 Lemma 2

import Definitions.hex_4b.hex_4d.Def_CityOLDC

namespace CityOLDC

/-- **CHR17 Lemma 2.** If `X₁, …, Xₙ` are `t`-wise independent `{0,1}`-valued
(`t ≥ 1`) with `Pr[Xᵢ = 1] ≥ 1 - ε`, then
`|E[∏ Xᵢ] - ∏ E[Xᵢ]| ≤ 2n(n²ε)^(t-1)`. -/
theorem lemma2 (n t : ℕ) (ht : 1 ≤ t) (μ : (Fin n → Bool) → ℝ) (hμ : IsDist μ)
    (hind : TWise μ t) (ε : ℝ) (hε : ∀ i, 1 - ε ≤ marg μ i true) :
    |∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ i, x i = true), μ x -
        ∏ i, marg μ i true| ≤ 2 * n * ((n : ℝ) ^ 2 * ε) ^ (t - 1) := by
  sorry

end CityOLDC
