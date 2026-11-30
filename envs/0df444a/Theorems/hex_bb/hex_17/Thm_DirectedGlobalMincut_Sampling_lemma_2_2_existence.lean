-- Prove2me | Theorems.hex_bb.hex_17.Thm_DirectedGlobalMincut_Sampling_lemma_2_2_existence
-- name    : DirectedGlobalMincut.Sampling.lemma_2_2_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:06:54.09513+00:00
-- url     : https://prove2.me/theorems/bb17a029-25a5-4e46-a5fa-0e67f963cbe6
-- title:
--   Lemma 2.2 (marginal contraction step), distributional form
-- statement:
--   This is the distributional content of the marginal contraction step (Lemma 2.2).
--
--   Let $G=(V,E)$ be a directed graph with root $r$, let $T$ be a spanning $r$-arborescence, and let $q:E\to\mathbb R_{\ge0}$ dominate some point of the $r$-arborescence polytope $\mathcal A_r$. Then there is a probability distribution on spanning $r$-arborescences $T'$, supported on finitely many arborescences, such that
--
--   $$\mathbb E\left[\mathbf 1_{T'}\right]\le\frac{\mathbf 1_T+q}{2}\qquad\text{coordinatewise.}$$
--
--   Iterating this step halves the excess of the inclusion probabilities above $q$ in each round, which drives the paper's tree-sampling argument. The distribution is given explicitly as convex weights $c_1,\dots,c_k$ on arborescences $U_1,\dots,U_k$; the running-time part of the lemma is not included.
--
--   **Formalization Note** `incidence U` is the indicator vector $\mathbf 1_U$ in $\mathbb R^E$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 2.2, p. 2, distributional guarantee E[1_{T'}] <= (1_T + q)/2 without the running time, proved on pp. 3-4 (Algorithm 1) from Lemma 3.1 and Edmonds' packing theorem; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
namespace DirectedGlobalMincut.Sampling

theorem lemma_2_2_existence {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (hq : Dominates G r q) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧
      ∀ e, ∑ i, c i * incidence (U i) e ≤ (incidence T e + q e) / 2 := by sorry

end DirectedGlobalMincut.Sampling
