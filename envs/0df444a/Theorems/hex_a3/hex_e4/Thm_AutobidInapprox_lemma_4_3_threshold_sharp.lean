-- Prove2me | Theorems.hex_a3.hex_e4.Thm_AutobidInapprox_lemma_4_3_threshold_sharp
-- name    : AutobidInapprox.lemma_4_3_threshold_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:06:07.070262+00:00
-- url     : https://prove2.me/theorems/a3e4e105-4f7e-5727-af05-cde3e481e65e
-- title:
--   The threshold $\lambda>2$ in Lemma 4.3 is asymptotically sharp
-- statement:
--   This theorem shows that the threshold $\lambda>2$ in Lemma 4.3 is asymptotically sharp. For $\lambda<2$ a sequence satisfying the hypotheses of Lemma 4.3 can have no sound round at all.
--
--   **Lemma 4.3** (source). For a second-price sequence of the label assignment gadget satisfying the $\beta$-approximate time-average RoS constraints with $\beta\le\eta M$, let
--   $$
--   \mathcal T_{\mathrm{sound}}=\Big\{t\in[T] : \bar m^{(t)}\le \frac{\lambda M|\Sigma|}{K}+1\Big\},
--   $$
--   where $\bar m^{(t)}$ is the second highest label multiplier in round $t$ and $\lambda>1$. Then $|\mathcal T_{\mathrm{sound}}|\ge T(\lambda-2)/\lambda$.
--
--   **Statement.** Let $n=|\Sigma|\ge2$, $\eta>0$, $M>1$, $K\ge0$ with $nM\le(M-1)K$, and $T\ge1$. There is a second-price sequence of the label assignment gadget that satisfies the $\eta M$-approximate time-average RoS constraints (Definition 4.1). In it, every label uses the multiplier
--   $$
--   \frac{2nM+K}{n+K}
--   $$
--   in every round. For every $\lambda$ with $\lambda M(n+K)<K(2M-1)$, the sequence has no sound round:
--   $$
--   \Big|\Big\{t\in[T] : \bar m^{(t)}\le\frac{\lambda M n}{K}+1\Big\}\Big| = 0 .
--   $$
--
--   Since $K(2M-1)/(M(n+K))\to2$ as $K\to\infty$ and $M\to\infty$, every $\lambda<2$ is covered for suitable parameters. The guarantee of Lemma 4.3 therefore cannot hold for any $\lambda<2$, and the factor $(\lambda-2)/\lambda$, which vanishes at $\lambda=2$, has the right threshold.
--
--   **Formalization Note** The gadget is `labelGadget L η M K`. The second highest multiplier is `secondHighest`, and the sequence is the constant sequence of `label_gadget_seq_revenue_bound_tight` with $\beta=\eta M$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 4.3 (pp. 19-20; proof p. 32, inequality (15)), Definition 4.1 (pp. 18-19), label assignment gadget equation (5) and Table 1 (p. 12)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The threshold `λ > 2` in Lemma 4.3 is asymptotically sharp** (arXiv:2602.09110v1, Lemma 4.3,
pp. 19-20, with `β ≤ ηM`). In the label assignment gadget with `n = |Σ| ≥ 2` labels, `η > 0`,
`M > 1` and `nM ≤ (M − 1)K`, there is a second-price sequence satisfying the `ηM`-approximate
time-average RoS constraints (Definition 4.1) in which every label uses the multiplier
`(2nM + K)/(n + K)` in every round. For every `λ` with `λM(n + K) < K(2M − 1)` this sequence has no
sound round: the second highest multiplier exceeds `λM|Σ|/K + 1` in all `T` rounds. Since
`K(2M − 1)/(M(n + K)) → 2` as `K, M → ∞`, the bound `|T_sound| ≥ T(λ − 2)/λ` of Lemma 4.3 cannot
be extended to any `λ < 2`. -/
theorem lemma_4_3_threshold_sharp (L : Type) [Fintype L] (hL : 2 ≤ Fintype.card L)
    (η M K : ℝ) (hη : 0 < η) (hM : 1 < M) (hK : 0 ≤ K)
    (hKM : (Fintype.card L : ℝ) * M ≤ (M - 1) * K) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ),
      (labelGadget L η M K).IsSecondPriceSeq T (η * M) m x ∧
      (∀ t σ, m t σ = (2 * Fintype.card L * M + K) / (Fintype.card L + K)) ∧
      ∀ lam : ℝ, lam * M * (Fintype.card L + K) < K * (2 * M - 1) →
        ((Finset.Icc 1 T).filter
          (fun t => secondHighest (m t) ≤ lam * M * Fintype.card L / K + 1)).card = 0 := by
  sorry

end AutobidInapprox
