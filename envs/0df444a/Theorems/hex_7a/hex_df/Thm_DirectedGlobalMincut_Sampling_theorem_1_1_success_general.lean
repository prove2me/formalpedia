-- Prove2me | Theorems.hex_7a.hex_df.Thm_DirectedGlobalMincut_Sampling_theorem_1_1_success_general
-- name    : DirectedGlobalMincut.Sampling.theorem_1_1_success_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:48:35.845153+00:00
-- url     : https://prove2.me/theorems/7adfc3bd-e9e6-5d79-97b0-4e43337a1b9e
-- title:
--   If $n-1<(1/2-\beta)2^t$: all rooted cuts of weight $\le(1+\beta)L$ are $1$-respected w.p. $>1/2$
-- statement:
--   Trade-off between the accuracy of the estimate $L$ and the number of contraction rounds in Theorem 1.1.
--
--   Let $G=(V,E)$ be a digraph with $n$ vertices, root $r$ and arc weights $w\ge0$. Let $L>0$ satisfy $w(\delta^-(S))\ge L$ for every rooted cut $S$ ($S\ne\emptyset$, $r\notin S$). Let $\beta\in\mathbb R$ and $t\in\mathbb N$ satisfy
--   $$n-1<\Big(\tfrac12-\beta\Big)2^t .$$
--   Then there is a probability distribution $\mu$ on spanning $r$-arborescences such that every rooted cut $S$ with $w(\delta^-(S))\le(1+\beta)L$ satisfies
--   $$\Pr_{T\sim\mu}\big[\,|T\cap\delta^-(S)|=1\,\big]>\frac12 .$$
--
--   The paper's choice is $\beta=1/3$, i.e. $\lambda<4L/3$, with $2^t\ge16n$, which gives $(1/2-\beta)2^t=2^t/6>n-1$. Any $\beta<1/2$ works, provided $t\ge\log_2\frac{n-1}{1/2-\beta}$. A coarser estimate of $\lambda$ therefore costs only an additive $\log_2\frac1{1/2-\beta}$ in the number of rounds, and the same distribution handles all rooted cuts up to weight $(1+\beta)L$, not only the minimum ones.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1 (p. 3): parameters L <= lambda < 4L/3 and t = ceil(log2(16 n)) give E[X] < 3/2; general trade-off between the approximation slack beta and the number of rounds t; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem theorem_1_1_success_general {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (L : ℝ) (hL : 0 < L) (hcut : ∀ S, IsRootedCut r S → L ≤ ∑ e ∈ G.enteringArcs S, w e)
    (β : ℝ) (t : ℕ) (ht : ((n : ℝ) - 1) < (1 / 2 - β) * 2 ^ t) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, w e ≤ (1 + β) * L →
        1 / 2 < ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
