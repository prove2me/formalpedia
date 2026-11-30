-- Prove2me | Theorems.hex_bc.hex_ac.Thm_DirectedGlobalMincut_Sampling_real_weight_sampling_amplified
-- name    : DirectedGlobalMincut.Sampling.real_weight_sampling_amplified
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:34:32.880383+00:00
-- url     : https://prove2.me/theorems/bcacea2b-8f99-5c5f-b8a7-9464f21ff59f
-- title:
--   Real weights: $R$ sampled trees all miss $S$ w.p. $\le (w(\delta^{in}(S))/L-1)^R$
-- statement:
--   Amplified tree sampling for real-weighted graphs.
--
--   Let $G$ be a directed graph with root $r$ and nonnegative real arc weights $w$. Suppose every rooted cut has weight at least $\lambda>0$, and let $0<L\le\lambda$. Then there is a finite probability distribution $(c_j,U_j)$ on spanning $r$-arborescences with the following property. Draw $R$ independent trees from it. Then, for every rooted cut $S$, the probability that none of them $1$-respects $S$ is at most
--   $$\Big(\frac{w(\delta^{\mathrm{in}}(S))}{L}-1\Big)^R .$$
--
--   For a rooted minimum cut $S^*$ with $L\le\lambda<\frac43L$ this is below $3^{-R}$. So $R=O(\log n)$ independent trees contain one that $1$-respects $S^*$ with high probability. This is the repetition step of the proof of Theorem 1.1, in existential form and for arbitrary real weights.
--
--   **Formalization Note** The $R$-fold product law is a sum over index sequences $\sigma\in\mathrm{Fin}\,R\to\mathrm{Fin}\,k$ weighted by $\prod_ic_{\sigma(i)}$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: 'Repeat the above independently O(log n) times ... With high probability, one tree 1-respects S*'; existential amplification for real weights with q = w/L; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem real_weight_sampling_amplified {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 0 < lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (L : ℝ) (hL0 : 0 < L) (hL : L ≤ lam) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧
      ∀ S, IsRootedCut r S → ∀ R : ℕ,
        ∑ σ : Fin R → Fin k, (∏ i, c (σ i)) *
          (if ∀ i, ¬ OneRespects G (U (σ i)) S then 1 else 0) ≤
          ((∑ e ∈ G.enteringArcs S, w e) / L - 1) ^ R := by sorry

end DirectedGlobalMincut.Sampling
