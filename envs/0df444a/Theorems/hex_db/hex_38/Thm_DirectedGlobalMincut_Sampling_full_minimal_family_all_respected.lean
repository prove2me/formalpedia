-- Prove2me | Theorems.hex_db.hex_38.Thm_DirectedGlobalMincut_Sampling_full_minimal_family_all_respected
-- name    : DirectedGlobalMincut.Sampling.full_minimal_family_all_respected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:09:43.435134+00:00
-- url     : https://prove2.me/theorems/db380132-e1fa-4d67-a17c-8e5d367367e0
-- title:
--   $|\mathcal M|=n-1$ ⇒ every arborescence 1-respects all minimal rooted min cuts
-- statement:
--   When the number of minimal rooted minimum cuts is maximal, every arborescence 1-respects all of them.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$ and nonnegative arc weights $w$, and let $\mathcal M$ be the family of inclusion-minimal rooted minimum cuts. If $|\mathcal M|=n-1$, the largest possible value (`minimal_rooted_min_cuts_disjoint`), then every spanning $r$-arborescence $T$ satisfies
--   $$|T\cap\delta^-(S)|=1\qquad\text{for all }S\in\mathcal M .$$
--
--   This is the extremal case of `minimal_cuts_crossing_budget`, which gives $|\mathcal M|+\#\{S\in\mathcal M\text{ not 1-respected}\}\le n-1$. For instance, in the out-star of `minimal_rooted_min_cuts_sharp`, any arborescence works and no sampling is needed. The randomness in Theorem 1.1 matters only when there are fewer minimal rooted minimum cuts.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (1-respecting arborescences and rooted minimum cuts, p. 2); extremal case of the crossing budget over the inclusion-minimal rooted minimum cuts; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem full_minimal_family_all_respected {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e)
    (hfull : (Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
      ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S)).card = n - 1)
    (T : Finset (Fin m)) (hT : IsTree G r T) :
    ∀ S, IsRootedMinimum G w r S → (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) →
      OneRespects G T S := by sorry

end DirectedGlobalMincut.Sampling
