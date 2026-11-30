-- Prove2me | Theorems.hex_94.hex_22.Thm_DirectedGlobalMincut_Sampling_minimal_cuts_crossing_budget
-- name    : DirectedGlobalMincut.Sampling.minimal_cuts_crossing_budget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:09:35.510714+00:00
-- url     : https://prove2.me/theorems/942224a1-89ff-5c7e-9cd2-4b285e183588
-- title:
--   Arborescences cross the minimal rooted min cuts at most $n-1$ times in total
-- statement:
--   Every spanning arborescence crosses the minimal rooted minimum cuts at most $n-1$ times in total.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$ and nonnegative arc weights $w$. Let $\mathcal M$ be the family of inclusion-minimal rooted minimum cuts, and let $T$ be any spanning $r$-arborescence. Then:
--
--   1. $\displaystyle\sum_{S\in\mathcal M}|T\cap\delta^-(S)|\le n-1$;
--   2. $|\mathcal M|+\bigl|\{S\in\mathcal M:\ |T\cap\delta^-(S)|\ne1\}\bigr|\le n-1$.
--
--   In particular, an arborescence fails to 1-respect at most $n-1-|\mathcal M|$ minimal rooted minimum cuts. When $|\mathcal M|=n-1$ (as in the out-star, `minimal_rooted_min_cuts_sharp`), every arborescence 1-respects all of them. This is a deterministic counterpart of the random crossing count $X=|T\cap\delta^-(S)|$ analysed in the proof of Theorem 1.1.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (1-respecting arborescences and rooted minimum cuts, p. 2) and the crossing count X = |T ∩ δ^-(S)| in the proof of Theorem 1.1 (p. 3); deterministic crossing budget over the inclusion-minimal rooted minimum cuts; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem minimal_cuts_crossing_budget {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (T : Finset (Fin m)) (hT : IsTree G r T) :
    let M := Finset.univ.filter (fun S : Finset (Fin n) => IsRootedMinimum G w r S ∧
      ∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S)
    ∑ S ∈ M, (T ∩ G.enteringArcs S).card ≤ n - 1 ∧
      M.card + (M.filter (fun S => ¬ OneRespects G T S)).card ≤ n - 1 := by sorry

end DirectedGlobalMincut.Sampling
