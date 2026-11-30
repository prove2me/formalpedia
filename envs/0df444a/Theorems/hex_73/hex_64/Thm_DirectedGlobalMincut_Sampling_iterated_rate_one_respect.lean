-- Prove2me | Theorems.hex_73.hex_64.Thm_DirectedGlobalMincut_Sampling_iterated_rate_one_respect
-- name    : DirectedGlobalMincut.Sampling.iterated_rate_one_respect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:59:35.094647+00:00
-- url     : https://prove2.me/theorems/7364df48-c998-55c7-aeba-c1261cf799db
-- title:
--   Rate-$\alpha$ contraction: $\Pr[T_t\ 1\text{-respects } S]\ge 2-q(\delta^-(S))-(1-\alpha)^t(n-1)$
-- statement:
--   Expected crossings and $1$-respecting probability for marginal contraction at an arbitrary rate.
--
--   Let $G=(V,E)$ be a digraph with $n$ vertices and root $r$, let $q:E\to\mathbb R_{\ge0}$, and let $0\le\alpha\le1$. Let $\kappa$ be a Markov kernel that maps $r$-arborescences to distributions over $r$-arborescences and satisfies
--   $$\mathbb E_{T'\sim\kappa(T)}[\mathbf 1_{T'}]\le(1-\alpha)\mathbf 1_T+\alpha q .$$
--   Start from an $r$-arborescence $T_0$ and let $T_t$ be the arborescence after $t$ rounds. For every $S\subseteq V$:
--
--   1. $$\mathbb E\,|T_t\cap\delta^-(S)|\le q(\delta^-(S))+(1-\alpha)^t(n-1);$$
--   2. if $S$ is a rooted cut ($S\ne\emptyset$, $r\notin S$), then $$\Pr\big[\,|T_t\cap\delta^-(S)|=1\,\big]\ge2-q(\delta^-(S))-(1-\alpha)^t(n-1).$$
--
--   Lemma 2.2 of the paper is the case $\alpha=1/2$. The statement shows how the number of rounds in Theorem 1.1 scales if each round contracts the excess above $q$ only by a factor $1-\alpha$: about $\log(16n)/\alpha$ rounds suffice for success probability above $1/2$ on every rooted cut with $q(\delta^-(S))<4/3$.
--
--   **Formalization Note** The law of $T_t$ is the $t$-fold iterate of $\mu\mapsto\mu.\mathrm{bind}\,\kappa$ applied to the point mass at $T_0$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, Lemma 2.2 and proof of Theorem 1.1 (p. 2-3), generalized from the contraction factor 1/2 to an arbitrary rate alpha in [0,1]; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem iterated_rate_one_respect {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (1 - α) * incidence T e + α * q e)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (S : Finset (Fin n)) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
        ∑ e ∈ G.enteringArcs S, q e + (1 - α) ^ t * ((n : ℝ) - 1) ∧
    (IsRootedCut r S →
      2 - ∑ e ∈ G.enteringArcs S, q e - (1 - α) ^ t * ((n : ℝ) - 1) ≤
        ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
          (if OneRespects G T S then 1 else 0)) := by sorry

end DirectedGlobalMincut.Sampling
