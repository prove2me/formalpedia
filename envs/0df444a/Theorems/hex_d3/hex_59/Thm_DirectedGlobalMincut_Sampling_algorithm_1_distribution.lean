-- Prove2me | Theorems.hex_d3.hex_59.Thm_DirectedGlobalMincut_Sampling_algorithm_1_distribution
-- name    : DirectedGlobalMincut.Sampling.algorithm_1_distribution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:32:27.842758+00:00
-- url     : https://prove2.me/theorems/d359fcf7-4eda-59ca-ab53-5d0751eccc59
-- title:
--   Algorithm 1: a distribution over arborescences with $\mathbb E[\mathbf 1_{T'}]=(\mathbf 1_T+h)/2$ exactly
-- statement:
--   This is the output law of Algorithm 1, driven by an arbitrary fractional solution of Lemma 3.1.
--
--   Let $G=(V,E)$ be a digraph with root $r$, let $T$ be a spanning $r$-arborescence, and let $h\in\mathbb R_{\ge0}^E$ satisfy
--   $$h(E)=n-1\qquad\text{and}\qquad(\mathbf 1_T+h)(\delta^-(S))\ge2\ \text{ for every rooted cut } S .$$
--   Then there is a probability distribution $(p_i)$ over spanning $r$-arborescences $T'_i$ such that
--
--   1. every $T'_i$ in the support uses only arcs of $T$ and arcs $e$ with $h(e)>0$;
--   2. the inclusion probabilities are exactly
--   $$\mathbb E[\mathbf 1_{T'}]=\sum_i p_i\,\mathbf 1_{T'_i}=\frac{\mathbf 1_T+h}{2}.$$
--
--   The distribution is the one produced by Algorithm 1. First draw a random swap structure $R$ with mean $h$; this is the integral flow of Lemma 3.1, which exists by `cut_polytope_swap_hull`. Then split the multigraph $T+R$ into two arborescences (`swap_structure_decomposition`) and output one of them uniformly at random. With $h\le q$, this is Lemma 2.2 with equality: $\mathbb E[\mathbf 1_{T'}\mid T]=(\mathbf 1_T+h)/2\le(\mathbf 1_T+q)/2$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Algorithm 1 and the computation E[1_{T'}] = (1_T + E[f])/2 (p. 4), with Lemma 3.1 (b)-(c) (p. 3): for any fractional h satisfying (b)-(c) there is a distribution over r-arborescences T' contained in T together with the support of h, with E[1_{T'}] = (1_T + h)/2 exactly; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem algorithm_1_distribution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e) (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (T' : ι → Finset (Fin m)),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, 0 < p i → IsTree G r (T' i) ∧ ∀ e ∈ T' i, e ∈ T ∨ 0 < h e) ∧
      ∀ e, ∑ i, p i * incidence (T' i) e = (incidence T e + h e) / 2 := by sorry

end DirectedGlobalMincut.Sampling
