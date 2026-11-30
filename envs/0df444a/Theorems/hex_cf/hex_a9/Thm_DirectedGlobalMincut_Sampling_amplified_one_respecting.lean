-- Prove2me | Theorems.hex_cf.hex_a9.Thm_DirectedGlobalMincut_Sampling_amplified_one_respecting
-- name    : DirectedGlobalMincut.Sampling.amplified_one_respecting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:30:55.252838+00:00
-- url     : https://prove2.me/theorems/cfa9571e-dac9-4b26-8db5-6548b30c09eb
-- title:
--   $O(\log n)$ independent tree samples 1-respect a rooted mincut w.h.p.
-- statement:
--   With $R$ independent samples, some arborescence 1-respects every light rooted cut except with probability $2^{-R}$.
--
--   Let $G=(V,E)$ be a directed graph on $n$ vertices with root $r$ and nonnegative integer arc weights $w$. Let $k\ge1$ be a lower bound on every rooted cut weight, and let $0<L\le k$ and $2^t\ge16n$. Then there is a single probability distribution $\mu$ on spanning $r$-arborescences with the following property. Draw $T_1,\dots,T_R$ independently from $\mu$. For every non-empty $S\subseteq V$ with $r\notin S$ and $w(\delta^-(S))<\tfrac43L$,
--
--   $$\Pr\big[\,|T_i\cap\delta^-(S)|\ne1\ \text{for all } i\le R\,\big]\le 2^{-R}.$$
--
--   With $k=\lambda$, $L\le\lambda<4L/3$ and $R=\lceil a\log_2 n\rceil$, this is the high-probability guarantee in the proof of Theorem 1.1: one of the $O(\log n)$ sampled trees 1-respects the rooted minimum cut $S^*$ with probability at least $1-n^{-a}$. The distribution $\mu$ does not depend on $S$, matching an algorithm that does not know $S^*$.
--
--   **Formalization Note** The $R$-fold independent product is written as a sum over tuples $x:\mathrm{Fin}\,R\to$ arc sets, weighted by $\prod_i\mu(x_i)$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Proof of Theorem 1.1, p. 3: sampling T_t after t = ceil(log2(16n)) rounds, 'Repeat the above independently O(log n) times ... With high probability, one tree 1-respects S*'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical
namespace DirectedGlobalMincut.Sampling

theorem amplified_one_respecting {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ)
    (k : ℕ) (hk : 1 ≤ k) (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e)
    (L : ℝ) (hL0 : 0 < L) (hLk : L ≤ k) (t : ℕ) (ht : 16 * n ≤ 2 ^ t) (R : ℕ) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, (w e : ℝ) < 4 / 3 * L →
        ∑ x : Fin R → Finset (Fin m), (∏ i, (μ (x i)).toReal) *
          (if ∀ i, ¬ OneRespects G (x i) S then 1 else 0) ≤ (1 / 2) ^ R := by sorry

end DirectedGlobalMincut.Sampling
