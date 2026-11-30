-- Prove2me | Theorems.hex_7a.hex_dd.Thm_DirectedGlobalMincut_Sampling_weighted_sampling_one_respect_bound
-- name    : DirectedGlobalMincut.Sampling.weighted_sampling_one_respect_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:15:05.729797+00:00
-- url     : https://prove2.me/theorems/7add6d33-dca6-4227-9535-2b437de2f4a9
-- title:
--   $\lambda\ge L$: $\exists\mu$, $\Pr[1\text{-respect } S]\ge2-w(\delta^-(S))/L-2^{-t}(n-1)$ for every rooted cut
-- statement:
--   The sampling guarantee of Theorem 1.1 for every rooted cut, with real weights.
--
--   Let $G=(V,E)$ be a digraph with $n$ vertices, root $r$ and arc weights $w\ge0$. Let $L>0$ be at most the rooted connectivity: $w(\delta^-(S))\ge L$ for every rooted cut $S$ ($S\ne\emptyset$, $r\notin S$). Then for every $t\ge0$ there is a probability distribution $\mu$ on spanning $r$-arborescences such that every rooted cut $S$ satisfies
--   $$\Pr_{T\sim\mu}\big[\,|T\cap\delta^-(S)|=1\,\big]\ \ge\ 2-\frac{w(\delta^-(S))}{L}-2^{-t}(n-1).$$
--
--   In the proof of Theorem 1.1 one takes $L=4C/5$ with $\lambda\le C\le5\lambda/4$, so that $L\le\lambda<4L/3$, and $t=\lceil\log_2(16n)\rceil$. The right-hand side then exceeds $1/2$ for every rooted minimum cut. The bound shows more: the same distribution $1$-respects every rooted cut of weight below $(3/2-2^{-t}(n-1))L$ with probability greater than $1/2$, and its guarantee degrades linearly in the weight of the cut.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1 (p. 3): q(e) = w_e / L with L <= lambda, Edmonds' packing gives x in A_r with x <= q, E[X] <= w(delta^-(S))/L + 2^-t (n-1), Pr[X = 1] >= 2 - E[X]; stated for every rooted cut and real weights; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem weighted_sampling_one_respect_bound {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (L : ℝ) (hL : 0 < L) (hcut : ∀ S, IsRootedCut r S → L ≤ ∑ e ∈ G.enteringArcs S, w e)
    (t : ℕ) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S →
        2 - (∑ e ∈ G.enteringArcs S, w e) / L - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) ≤
          ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
