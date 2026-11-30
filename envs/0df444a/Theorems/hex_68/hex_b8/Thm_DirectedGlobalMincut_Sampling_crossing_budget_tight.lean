-- Prove2me | Theorems.hex_68.hex_b8.Thm_DirectedGlobalMincut_Sampling_crossing_budget_tight
-- name    : DirectedGlobalMincut.Sampling.crossing_budget_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:54:44.946728+00:00
-- url     : https://prove2.me/theorems/68b80995-5459-51b4-b6e0-784ca14e0677
-- title:
--   Crossing budget is tight: an exact contraction chain with $\mathbb E[X]=1+2^{-t}(n-2)$
-- statement:
--   The crossing budget $2^{-t}(n-1)$ in the proof of Theorem 1.1 is attained up to an additive constant.
--
--   For every $k\ge0$ and $t\ge0$ there are a directed graph $G$ on $n=k+2$ vertices with root $0$, two spanning $0$-arborescences $T_0,T_1$, and a rooted cut $S$ with the following properties.
--
--   1. $T_0$ crosses $S$ in $k+1=n-1$ arcs, while $T_1$ crosses it once, so $x=\mathbf 1_{T_1}\in\mathcal A_0$ has $x(\delta^-(S))=1$.
--   2. Run any exact Marginal Contraction chain for $t$ rounds from $T_0$: a Markov kernel $\kappa$ on arborescences with $\mathbb E_{\kappa(T)}[\mathbf 1_{T'}]=(\mathbf 1_T+x)/2$. Then the final tree $T_t$ has expected number of crossings
--   $$\mathbb E\big[|T_t\cap\delta^-(S)|\big]=1+2^{-t}(n-2).$$
--
--   The proof of Theorem 1.1 bounds $\mathbb E[X]\le q(\delta^-(S^*))+2^{-t}(n-1)$ and needs this to be below $3/2$. In this instance $\mathbb E[X]<3/2$ holds iff $2^t>2(n-2)$. So the expectation argument requires $t\ge\log_2 n-O(1)$ rounds, matching the choice $t=\lceil\log_2(16n)\rceil$ of the source up to an additive constant.
--
--   **Formalization Note** The graph has a star $0\to v$ (the tree $T_0$) and a path $1\to2\to\cdots\to k+1$; $T_1$ is the arc $0\to1$ plus the path, and $S=V\setminus\{0\}$. The $t$-round law is the $t$-fold `bind` of $\kappa$ starting from the point mass at $T_0$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1, p. 3: 'E[X] <= q(delta^-(S*)) + 2^{-t}(n-1)' with t = ceil(log2(16n)); sharpness of the crossing budget: an instance where every exact Marginal Contraction chain has E[X] = 1 + 2^{-t}(n-2); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem crossing_budget_tight (k t : ℕ) :
    ∃ (G : Graph (k + 2) (2 * k + 1)) (T₀ T₁ : Finset (Fin (2 * k + 1))) (S : Finset (Fin (k + 2))),
      IsTree G 0 T₀ ∧ IsTree G 0 T₁ ∧ IsRootedCut 0 S ∧
      (T₀ ∩ G.enteringArcs S).card = k + 1 ∧ (T₁ ∩ G.enteringArcs S).card = 1 ∧
      ∀ κ : Finset (Fin (2 * k + 1)) → PMF (Finset (Fin (2 * k + 1))),
        (∀ T, IsTree G 0 T → ∀ T' ∈ (κ T).support, IsTree G 0 T') →
        (∀ T, IsTree G 0 T → ∀ e,
          ∑ T', ((κ T) T').toReal * incidence T' e = (incidence T e + incidence T₁ e) / 2) →
        ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
            ((T ∩ G.enteringArcs S).card : ℝ) = 1 + (2 : ℝ)⁻¹ ^ t * k := by sorry

end DirectedGlobalMincut.Sampling
