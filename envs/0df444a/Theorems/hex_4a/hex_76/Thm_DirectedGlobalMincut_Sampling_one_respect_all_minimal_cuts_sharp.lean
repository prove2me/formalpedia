-- Prove2me | Theorems.hex_4a.hex_76.Thm_DirectedGlobalMincut_Sampling_one_respect_all_minimal_cuts_sharp
-- name    : DirectedGlobalMincut.Sampling.one_respect_all_minimal_cuts_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:07:55.958523+00:00
-- url     : https://prove2.me/theorems/4a768dd7-af5b-522e-b870-7ba2b3f21b28
-- title:
--   $T_t$ 1-respects all minimal rooted min cuts except w.p. $\frac{(n-1)(n-2)}{2}2^{-t}$
-- statement:
--   Iterated marginal contraction 1-respects all minimal rooted minimum cuts except with probability $\tfrac{(n-1)(n-2)}{2}2^{-t}$.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$ and nonnegative weights $w$. Let $\kappa$ be a marginal contraction kernel for $q$: every spanning $r$-arborescence $T$ is mapped to a random spanning $r$-arborescence $T'$ with $\mathbb E[\mathbf 1_{T'}\mid T]\le(\mathbf 1_T+q)/2$. Assume $q(\delta^-(S))\le1$ for every rooted minimum cut $S$. Let $T_t$ be the arborescence after $t$ rounds from $T_0$. Then
--   $$\Pr\bigl[\exists\,S\ \text{minimal rooted minimum cut with } |T_t\cap\delta^-(S)|\ne1\bigr]\le\frac{n-1}{2}\,(n-2)\,2^{-t}.$$
--
--   This halves the bound of `one_respect_all_minimal_cuts`. Singleton cuts are 1-respected by every arborescence (`tree_one_respects_singletons`), so only minimal cuts with at least two vertices can fail. These are pairwise disjoint subsets of $V\setminus\{r\}$ (`minimal_rooted_min_cuts_disjoint`), so there are at most $(n-1)/2$ of them. The claim then follows from `one_respect_family_union_bound`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3: E[X] <= q(delta^-(S)) + 2^{-t}(n-1), Pr[X=1] >= 2 - E[X]) with a union bound over the non-singleton inclusion-minimal rooted minimum cuts, of which there are at most (n-1)/2; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respect_all_minimal_cuts_sharp {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (hq : ∀ S, IsRootedMinimum G w r S → ∑ e ∈ G.enteringArcs S, q e ≤ 1)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
      (if ∃ S, IsRootedMinimum G w r S ∧ (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) ∧
          ¬ OneRespects G T S then 1 else 0) ≤
      ((n : ℝ) - 1) / 2 * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) := by sorry

end DirectedGlobalMincut.Sampling
