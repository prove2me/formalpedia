-- Prove2me | Theorems.hex_90.hex_6b.Thm_DirectedGlobalMincut_Sampling_tree_sampling_existence
-- name    : DirectedGlobalMincut.Sampling.tree_sampling_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:09:14.112477+00:00
-- url     : https://prove2.me/theorems/906b6809-048f-4349-b2f2-0b7455a69e43
-- title:
--   Tree sampling: a distribution on arborescences that 1-respects every light rooted cut
-- statement:
--   This is the probabilistic core of the proof of Theorem 1.1: the tree-sampling distribution exists.
--
--   Let $G=(V,E)$ be a directed graph on $n$ vertices with root $r$, and let $q:E\to\mathbb R_{\ge0}$ dominate some point of the $r$-arborescence polytope $\mathcal A_r$. Let $t$ be a natural number with $2^t\ge16n$. Then there is a probability distribution $\mu$ on arc sets such that
--
--   1. every arc set in the support of $\mu$ is a spanning $r$-arborescence;
--   2. for every non-empty $S\subseteq V$ with $r\notin S$ and $q(\delta^-(S))<4/3$,
--   $$\Pr_{T\sim\mu}\left[\,|T\cap\delta^-(S)|=1\,\right]>\frac12 .$$
--
--   In the paper, $q=w/L$ with $L\le\lambda<4L/3$, so every rooted minimum cut $S^*$ has $q(\delta^-(S^*))=\lambda/L<4/3$. A tree drawn from $\mu$ (obtained by $t=\lceil\log_2(16n)\rceil$ rounds of the marginal contraction step) therefore 1-respects $S^*$ with probability greater than $1/2$. This is what makes cut recovery from $O(\log n)$ sampled trees succeed with high probability.
--
--   **Formalization Note** "1-respects" is `OneRespects G T S`, meaning $|T\cap\delta^-(S)|=1$; probabilities are the real parts of the `PMF` masses.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Proof of Theorem 1.1, p. 3 (paragraphs 'Starting from any arborescence T0, apply Lemma 2.2 for t rounds ...' through 'T_t 1-respects S* with probability greater than 1/2'), with q = w/L and t = ceil(log2(16n)); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
open Classical
namespace DirectedGlobalMincut.Sampling

theorem tree_sampling_existence {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (hq : Dominates G r q) (t : ℕ) (ht : 16 * n ≤ 2 ^ t) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, q e < 4 / 3 →
        1 / 2 < ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
