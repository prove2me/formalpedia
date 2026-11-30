-- Prove2me | Theorems.hex_af.hex_c0.Thm_DirectedGlobalMincut_Sampling_dominated_sampling_one_respect
-- name    : DirectedGlobalMincut.Sampling.dominated_sampling_one_respect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:10:36.511144+00:00
-- url     : https://prove2.me/theorems/afc00ddd-6767-5d03-b413-bfea5d9694b3
-- title:
--   If $q$ dominates $A_r$: $\exists\mu$, $\Pr[1\text{-respect } S]\ge2-q(\delta^-(S))-2^{-t}(n-1)$ for all $S$
-- statement:
--   Existence of a sampling distribution with uniform guarantees on every cut.
--
--   Let $G=(V,E)$ be a digraph with $n$ vertices and root $r$, and let $q:E\to\mathbb R_{\ge0}$ dominate some point $x$ of the arborescence polytope $A_r$ (that is, $x\le q$ coordinatewise). For every $t\ge0$ there is a probability distribution $\mu$ on spanning $r$-arborescences such that, for $T\sim\mu$:
--
--   1. for every $S\subseteq V$, $$\mathbb E\,|T\cap\delta^-(S)|\le q(\delta^-(S))+2^{-t}(n-1);$$
--   2. for every rooted cut $S$ ($S\ne\emptyset$, $r\notin S$), $$\Pr\big[\,|T\cap\delta^-(S)|=1\,\big]\ge2-q(\delta^-(S))-2^{-t}(n-1).$$
--
--   The distribution is that of $t$ rounds of the marginal contraction of Lemma 2.2, started from an arbitrary $r$-arborescence; one exists because $A_r\ne\emptyset$. A single distribution serves all cuts simultaneously. With $q=w/L$ and $2^t\ge16n$, every rooted cut of weight below $4L/3$ is $1$-respected with probability greater than $1/2$, which is the guarantee used in the proof of Theorem 1.1.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, Lemma 2.2 and proof of Theorem 1.1 (p. 2-3): t rounds of marginal contraction from any arborescence, E[X] <= q(delta^-(S)) + 2^-t (n-1) and Pr[X = 1] >= 2 - E[X], uniformly over all cuts S; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem dominated_sampling_one_respect {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (hq : Dominates G r q) (t : ℕ) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      (∀ S, ∑ T, (μ T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
        ∑ e ∈ G.enteringArcs S, q e + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1)) ∧
      ∀ S, IsRootedCut r S →
        2 - ∑ e ∈ G.enteringArcs S, q e - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) ≤
          ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling
