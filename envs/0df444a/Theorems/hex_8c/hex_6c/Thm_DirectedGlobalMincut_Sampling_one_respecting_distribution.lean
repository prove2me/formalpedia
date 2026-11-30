-- Prove2me | Theorems.hex_8c.hex_6c.Thm_DirectedGlobalMincut_Sampling_one_respecting_distribution
-- name    : DirectedGlobalMincut.Sampling.one_respecting_distribution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:16:03.495374+00:00
-- url     : https://prove2.me/theorems/8c6cb6b7-4f1d-4349-8d50-cbd5c91f870f
-- title:
--   A random arborescence 1-respects every rooted minimum cut with probability above 1/2
-- statement:
--   This is the non-algorithmic content of the proof of Theorem 1.1: a 1-respecting arborescence exists with probability more than one half.
--
--   Let $G=(V,E)$ be a directed graph on $n$ vertices with root $r$ and nonnegative integer arc weights $w_e$. Let $k\ge1$ be a lower bound on the rooted min-cut value, i.e. $w(\delta^-(S))\ge k$ for every non-empty $S\subseteq V$ with $r\notin S$. Let $0<L\le k$ and let $t$ satisfy $2^t\ge16n$. Then there is a probability distribution $\mu$ on spanning $r$-arborescences such that every rooted cut $S$ with
--   $$w(\delta^-(S))<\tfrac43L$$
--   satisfies
--   $$\Pr_{T\sim\mu}\big[\,|T\cap\delta^-(S)|=1\,\big]>\tfrac12 .$$
--
--   In the paper, $k=\lambda$ is the rooted min-cut value and $L\le\lambda<4L/3$ is obtained from an approximate rooted min cut. Every rooted minimum cut $S^*$ then has $w(\delta^-(S^*))=\lambda<4L/3$, so a tree sampled from $\mu$ 1-respects $S^*$ with probability greater than $1/2$, and the cut-recovery step applies to it.
--
--   **Formalization Note** The distribution is a `PMF` on arc sets; "1-respects" is `OneRespects G T S`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Proof of Theorem 1.1, p. 3: with L <= lambda < 4L/3 and q(e) = w_e/L, Edmonds' packing gives x in A_r with x <= q, and t = ceil(log2(16n)) rounds of Lemma 2.2 give a tree T_t that 1-respects a rooted minimum cut S* with probability > 1/2; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical
namespace DirectedGlobalMincut.Sampling

theorem one_respecting_distribution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ)
    (k : ℕ) (hk : 1 ≤ k) (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e)
    (L : ℝ) (hL0 : 0 < L) (hLk : L ≤ k) (t : ℕ) (ht : 16 * n ≤ 2 ^ t) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, (w e : ℝ) < 4 / 3 * L →
        1 / 2 < ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
