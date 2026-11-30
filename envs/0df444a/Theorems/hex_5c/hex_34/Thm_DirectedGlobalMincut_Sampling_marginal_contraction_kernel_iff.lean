-- Prove2me | Theorems.hex_5c.hex_34.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_kernel_iff
-- name    : DirectedGlobalMincut.Sampling.marginal_contraction_kernel_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:47:07.278523+00:00
-- url     : https://prove2.me/theorems/5c34ffd2-bc84-5f68-8ca4-21f8d7addfe2
-- title:
--   Lemma 2.2's domination hypothesis is necessary: marginal contraction at every $T$ iff $q$ dominates $\mathcal A_r$
-- statement:
--   The domination hypothesis of Lemma 2.2 (marginal contraction) is necessary as well as sufficient.
--
--   Let $G=(V,E)$ be a digraph with root $r$ that has at least one spanning $r$-arborescence, and let $q\in\mathbb R_{\ge0}^E$. The following are equivalent:
--
--   1. $q$ dominates some point of the arborescence polytope $\mathcal A_r$, i.e. $x\le q$ for some $x\in\mathcal A_r$;
--   2. there is a sampling rule $T\mapsto T'$ (a Markov kernel on edge sets) that maps every spanning $r$-arborescence $T$ to a random spanning $r$-arborescence $T'$ with
--   $$\mathbb E[\mathbf 1_{T'}\mid T]\le\frac{\mathbf 1_T+q}{2}.$$
--
--   The direction (1) $\Rightarrow$ (2) is Lemma 2.2. The converse shows that the lemma cannot be applied under any weaker condition on $q$: a marginal contraction step that works at every arborescence forces $q$ to dominate a point of $\mathcal A_r$, even though that point is never computed. In the proof of Theorem 1.1 this means the guess $L$ is usable exactly when $w/L$ dominates $\mathcal A_r$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 2.2 (p. 2): the hypothesis 'q dominating some point of A_r' is also necessary for the conclusion E[1_{T'} | T] <= (1_T + q)/2 to be available at every r-arborescence T; the converse uses the iteration p_t <= (1 - 2^{-t}) q + 2^{-t} 1_{T_0} from the proof of Theorem 1.1 (p. 3); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem marginal_contraction_kernel_iff {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (hq : ∀ e, 0 ≤ q e) (hT : ∃ T, IsTree G r T) :
    Dominates G r q ↔ ∃ κ : Finset (Fin m) → PMF (Finset (Fin m)),
      (∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T') ∧
      (∀ T, IsTree G r T → ∀ e,
        ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2) := by sorry

end DirectedGlobalMincut.Sampling
