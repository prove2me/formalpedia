-- Prove2me | Theorems.hex_6e.hex_2e.Thm_DirectedGlobalMincut_Sampling_one_respected_min_cuts_lattice
-- name    : DirectedGlobalMincut.Sampling.one_respected_min_cuts_lattice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:29:36.036562+00:00
-- url     : https://prove2.me/theorems/6e2e7924-f442-5fa5-911a-12049daebb9b
-- title:
--   Rooted min cuts 1-respected by $T$ are closed under $\cap$ and $\cup$
-- statement:
--   Rooted minimum cuts 1-respected by a fixed arborescence form a lattice.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and nonnegative weights $w$, and let $T$ be a spanning $r$-arborescence. Let $S_1,S_2$ be rooted minimum cuts (nonempty, $r\notin S_i$, of minimum weight $w(\delta^-(S_i))$ among rooted cuts) that are both 1-respected by $T$, i.e. $|T\cap\delta^-(S_1)|=|T\cap\delta^-(S_2)|=1$. If $S_1\cap S_2\neq\emptyset$, then:
--
--   1. $S_1\cap S_2$ and $S_1\cup S_2$ are rooted minimum cuts;
--   2. both are 1-respected by $T$.
--
--   This is the uncrossing structure behind cut recovery (Theorem 2.1, from [CLN+22]). The proof uses submodularity of the in-cut function,
--   $$w(\delta^-(A\cap B))+w(\delta^-(A\cup B))\le w(\delta^-(A))+w(\delta^-(B)),$$
--   twice: once for the weights $w$, and once for the indicator $\mathbf 1_T$, using that every arborescence enters every rooted cut at least once.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Theorem 2.1 (Cut recovery, [CLN+22, Theorem 2.7]), p. 2: given an r-arborescence T, a valid rooted min cut 1-respected by T is recovered; structural fact behind the recovery: rooted minimum cuts 1-respected by T are closed under intersection and union (submodularity of the in-cut function); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem one_respected_min_cuts_lattice {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (T : Finset (Fin m)) (hT : IsTree G r T) (S₁ S₂ : Finset (Fin n))
    (h₁ : IsRootedMinimum G w r S₁) (h₂ : IsRootedMinimum G w r S₂)
    (o₁ : OneRespects G T S₁) (o₂ : OneRespects G T S₂) (hne : (S₁ ∩ S₂).Nonempty) :
    IsRootedMinimum G w r (S₁ ∩ S₂) ∧ IsRootedMinimum G w r (S₁ ∪ S₂) ∧
      OneRespects G T (S₁ ∩ S₂) ∧ OneRespects G T (S₁ ∪ S₂) := by sorry

end DirectedGlobalMincut.Sampling
