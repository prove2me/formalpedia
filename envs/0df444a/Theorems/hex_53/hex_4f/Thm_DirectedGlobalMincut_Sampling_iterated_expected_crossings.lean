-- Prove2me | Theorems.hex_53.hex_4f.Thm_DirectedGlobalMincut_Sampling_iterated_expected_crossings
-- name    : DirectedGlobalMincut.Sampling.iterated_expected_crossings
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:52:53.828358+00:00
-- url     : https://prove2.me/theorems/534fae6a-9410-5416-b5bf-2791487db95e
-- title:
--   After $t$ contraction rounds: $\mathbb E|T_t\cap\delta^-(S)|\le q(\delta^-(S))+2^{-t}(n-1)$
-- statement:
--   The expected crossing number after $t$ rounds of marginal contraction.
--
--   Let $G=(V,E)$ be a digraph with $n$ vertices and root $r$, and let $q:E\to\mathbb R_{\ge0}$. Let $\kappa$ be a Markov kernel on arc sets that maps $r$-arborescences to distributions over $r$-arborescences and satisfies the marginal-contraction inequality of Lemma 2.2:
--   $$\mathbb E_{T'\sim\kappa(T)}[\mathbf 1_{T'}]\le\frac{\mathbf 1_T+q}{2}\quad\text{for every }r\text{-arborescence }T .$$
--   Start from an $r$-arborescence $T_0$, apply $\kappa$ for $t$ rounds, and let $T_t$ be the resulting random arborescence. Then for every vertex set $S\subseteq V$, with $X=|T_t\cap\delta^-(S)|$,
--
--   1. $$\mathbb E[X]\le(1-2^{-t})\,q(\delta^-(S))+2^{-t}\,|T_0\cap\delta^-(S)|;$$
--   2. $$\mathbb E[X]\le q(\delta^-(S))+2^{-t}(n-1).$$
--
--   Inequality 2 is the estimate in the proof of Theorem 1.1. For a rooted minimum cut $S^*$ with $q=w/L$ it gives $\mathbb E[X]\le\lambda/L+2^{-t}(n-1)<3/2$, and therefore $T_t$ $1$-respects $S^*$ with probability greater than $1/2$.
--
--   **Formalization Note** The law of $T_t$ is the $t$-fold iterate of $\mu\mapsto\mu.\mathrm{bind}\,\kappa$ applied to the point mass at $T_0$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1 (p. 3): p_t <= (1-2^-t) q + 2^-t 1_{T0} and E[X] <= q(delta^-(S*)) + 2^-t (n-1); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem iterated_expected_crossings {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (S : Finset (Fin n)) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
        (1 - (2 : ℝ)⁻¹ ^ t) * ∑ e ∈ G.enteringArcs S, q e +
          (2 : ℝ)⁻¹ ^ t * ((T₀ ∩ G.enteringArcs S).card : ℝ) ∧
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal * ((T ∩ G.enteringArcs S).card : ℝ) ≤
        ∑ e ∈ G.enteringArcs S, q e + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) := by sorry

end DirectedGlobalMincut.Sampling
