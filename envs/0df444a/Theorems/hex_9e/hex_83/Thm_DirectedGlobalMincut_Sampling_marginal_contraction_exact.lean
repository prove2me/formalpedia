-- Prove2me | Theorems.hex_9e.hex_83.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_exact
-- name    : DirectedGlobalMincut.Sampling.marginal_contraction_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:30:39.983321+00:00
-- url     : https://prove2.me/theorems/9e8304ef-9d28-50bd-a330-1cf23ad7606f
-- title:
--   Exact marginal contraction: $\mathbb E[\mathbf 1_{T'}]=(\mathbf 1_T+x)/2$ for every $x\in\mathcal A_r$
-- statement:
--   Exact marginal contraction.
--
--   Let $T$ be a spanning $r$-arborescence of $G$, and let $x$ be any point of the arborescence polytope $\mathcal A_r=\operatorname{conv}\{\mathbf 1_R:\ R \text{ an } r\text{-arborescence}\}$. Then there is a probability distribution over spanning $r$-arborescences $T'$ whose marginals are exactly the midpoint of $\mathbf 1_T$ and $x$:
--
--   $$\mathbb E[\mathbf 1_{T'}]=\frac{\mathbf 1_T+x}{2}.$$
--
--   Lemma 2.2 of the source asserts the inequality $\mathbb E[\mathbf 1_{T'}\mid T]\le\frac{\mathbf 1_T+q}{2}$ for any $q$ dominating some $x\in\mathcal A_r$. This statement gives equality with $x$ itself. Iterating it from $T_0$ gives $\mathbb E[\mathbf 1_{T_t}]=(1-2^{-t})x+2^{-t}\mathbf 1_{T_0}$ exactly, i.e. the marginals converge to any prescribed point of $\mathcal A_r$ at rate $2^{-t}$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 2.2 (Marginal Contraction), p. 2: 'E[1_{T'} | T] <= (1_T + q)/2'; strengthened to equality (1_T + x)/2 for any x in A_r; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
namespace DirectedGlobalMincut.Sampling

theorem marginal_contraction_exact {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (x : Fin m → ℝ) (hx : x ∈ arborescencePolytope G r) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧
      ∀ e, ∑ i, c i * incidence (U i) e = (incidence T e + x e) / 2 := by sorry

end DirectedGlobalMincut.Sampling
