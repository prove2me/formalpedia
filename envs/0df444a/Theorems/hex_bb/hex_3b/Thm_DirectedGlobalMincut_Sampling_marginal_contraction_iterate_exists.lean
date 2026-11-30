-- Prove2me | Theorems.hex_bb.hex_3b.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_iterate_exists
-- name    : DirectedGlobalMincut.Sampling.marginal_contraction_iterate_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:07.358265+00:00
-- url     : https://prove2.me/theorems/bb3b8f3b-647d-5586-accc-6a7f460f98ff
-- title:
--   $t$ rounds of exact marginal contraction: a tree mixture with marginals $(1-2^{-t})x+2^{-t}\mathbf 1_{T_0}$
-- statement:
--   $t$ rounds of exact marginal contraction, as a finite mixture of arborescences.
--
--   Let $T_0$ be a spanning $r$-arborescence of $G$, let $x$ be a point of the arborescence polytope $\mathcal A_r=\operatorname{conv}\{\mathbf 1_R:\ R\text{ a spanning } r\text{-arborescence}\}$, and let $t\ge0$. Then there are finitely many spanning $r$-arborescences $U_1,\dots,U_k$ and convex weights $c_1,\dots,c_k\ge0$, $\sum_i c_i=1$, such that for every arc $e$
--
--   $$\sum_{i=1}^k c_i\,\mathbf 1_{U_i}(e)=(1-2^{-t})\,x_e+2^{-t}\,\mathbf 1_{T_0}(e).$$
--
--   This is the law of $T_t$ after $t$ rounds of the Marginal Contraction step (Lemma 2.2) started at $T_0$, in its exact form: Section 2 of the source iterates Lemma 2.2 to get $\mathbb E[\mathbf 1_{T_t}]\le(1-2^{-t})q+2^{-t}\mathbf 1_{T_0}$, which is what makes $T_t$ $1$-respect every near-minimum rooted cut with probability above $1/2$ once $2^t\ge16n$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 2.1 from Lemma 2.2, p. 3: iterating Marginal Contraction t times gives 'E[1_{T_t}] <= (1-2^{-t}) q + 2^{-t} 1_{T_0}'; here the exact existence version for x in A_r; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
namespace DirectedGlobalMincut.Sampling

theorem marginal_contraction_iterate_exists {n m : ℕ} (G : Graph n m) (r : Fin n) (T₀ : Finset (Fin m))
    (hT₀ : IsTree G r T₀) (x : Fin m → ℝ) (hx : x ∈ arborescencePolytope G r) (t : ℕ) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧
      ∀ e, ∑ i, c i * incidence (U i) e =
        (1 - (2 : ℝ)⁻¹ ^ t) * x e + (2 : ℝ)⁻¹ ^ t * incidence T₀ e := by sorry

end DirectedGlobalMincut.Sampling
