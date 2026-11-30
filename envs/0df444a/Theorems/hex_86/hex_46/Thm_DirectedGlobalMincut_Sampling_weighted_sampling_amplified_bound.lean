-- Prove2me | Theorems.hex_86.hex_46.Thm_DirectedGlobalMincut_Sampling_weighted_sampling_amplified_bound
-- name    : DirectedGlobalMincut.Sampling.weighted_sampling_amplified_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:22:27.568116+00:00
-- url     : https://prove2.me/theorems/86464d9e-66e4-460e-81e7-cd9ca6d4c453
-- title:
--   $R$ samples miss $S$ w.p. $\le(w(\delta^-(S))/L+2^{-t}(n-1)-1)^R$
-- statement:
--   Failure probability of $R$ independent samples, for every rooted cut.
--
--   Let $G=(V,E)$ be a digraph with $n$ vertices, root $r$ and arc weights $w\ge0$. Let $L>0$ satisfy $w(\delta^-(S))\ge L$ for every rooted cut $S$ ($S\ne\emptyset$, $r\notin S$). For all $t,R\ge0$ there is a probability distribution $\mu$ on spanning $r$-arborescences such that, when $T_1,\dots,T_R$ are drawn independently from $\mu$, every rooted cut $S$ satisfies
--   $$\Pr\big[\text{no }T_i\text{ 1-respects }S\big]\ \le\ \Big(\frac{w(\delta^-(S))}{L}+2^{-t}(n-1)-1\Big)^R .$$
--
--   For a rooted minimum cut with $L\le\lambda<4L/3$ and $2^t\ge16n$, the base is below $1/2$, so $R=O(\log n)$ repetitions fail with probability at most $n^{-c}$. This is the high-probability guarantee of Theorem 1.1. The bound also quantifies how quickly the guarantee decays for heavier cuts.
--
--   **Formalization Note** The $R$ independent samples are encoded as tuples $x:\mathrm{Fin}\,R\to$ arc sets with product weight $\prod_i\mu(x_i)$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1 (p. 3): 'Repeat the above independently O(log n) times'; explicit failure probability for every rooted cut with real weights; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem weighted_sampling_amplified_bound {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (L : ℝ) (hL : 0 < L) (hcut : ∀ S, IsRootedCut r S → L ≤ ∑ e ∈ G.enteringArcs S, w e)
    (t R : ℕ) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∀ S, IsRootedCut r S →
        ∑ x : Fin R → Finset (Fin m), (∏ i, (μ (x i)).toReal) *
            (if ∀ i, ¬ OneRespects G (x i) S then 1 else 0) ≤
          ((∑ e ∈ G.enteringArcs S, w e) / L + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) - 1) ^ R := by sorry

end DirectedGlobalMincut.Sampling
