-- Prove2me | Theorems.hex_9c.hex_79.Thm_DirectedGlobalMincut_Sampling_one_respect_minimal_global_cuts_sharp
-- name    : DirectedGlobalMincut.Sampling.one_respect_minimal_global_cuts_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:17:29.102132+00:00
-- url     : https://prove2.me/theorems/9c79b573-17c1-5739-9bbb-7faea9b6bd22
-- title:
--   $T_t$ 1-respects all minimal global min cuts $\not\ni r$ except w.p. $\frac{(n-1)(n-2)}{2}2^{-t}$
-- statement:
--   Sampling in $G$ 1-respects all minimal global minimum cuts avoiding the root, except with probability $\tfrac{(n-1)(n-2)}{2}2^{-t}$.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with nonnegative arc weights $w$ and a vertex $r$. Let $\kappa$ be a marginal contraction kernel for $q$ on spanning $r$-arborescences: $\mathbb E[\mathbf 1_{T'}\mid T]\le(\mathbf 1_T+q)/2$. Suppose $q(\delta^-(S))\le1$ for every global minimum cut $S$. Let $T_t$ be the arborescence after $t$ rounds from $T_0$. Then
--   $$\Pr\bigl[\exists\,S\ \text{minimal global min cut},\ r\notin S,\ |T_t\cap\delta^-(S)|\ne1\bigr]\le\frac{n-1}{2}\,(n-2)\,2^{-t}.$$
--
--   This halves `one_respect_minimal_global_cuts`. Singleton cuts are always 1-respected (`tree_one_respects_singletons`). The non-singleton minimal global minimum cuts avoiding $r$ are pairwise disjoint (`minimal_global_min_cuts_structure`), so there are at most $(n-1)/2$ of them. `one_respect_family_union_bound` finishes the proof.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3: global minimum cut avoiding r; E[X] <= q(delta^-(S)) + 2^{-t}(n-1)) with a union bound over the non-singleton inclusion-minimal global minimum cuts avoiding r, at most (n-1)/2 of them; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respect_minimal_global_cuts_sharp {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (hq : ∀ S, IsMinimumCut G w S → ∑ e ∈ G.enteringArcs S, q e ≤ 1)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
      (if ∃ S, IsMinimumCut G w S ∧ (∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) ∧
          r ∉ S ∧ ¬ OneRespects G T S then 1 else 0) ≤
      ((n : ℝ) - 1) / 2 * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) := by sorry

end DirectedGlobalMincut.Sampling
