-- Prove2me | Theorems.hex_71.hex_5f.Thm_SPGT_Tools_lemma_2_3_hole
-- name    : SPGT.Tools.lemma_2_3_hole
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:37.892479+00:00
-- url     : https://prove2.me/theorems/715f54f1-dbdc-4eb3-a03b-d7aa466dc5a2
-- title:
--   CRST 2.3 (subpath of a hole)
-- statement:
--   Let $G$ be a Berge graph and let $X\subseteq V(G)$ be anticonnected (i.e. $\overline G|X$ is connected; the empty set counts as anticonnected). Let $C$ be a hole in $G\setminus X$ and let $Q$ be the subpath $c_i,c_{i+1},\dots,c_{i+k}$ of $C$ (indices modulo $|C|$, $k<|C|$) whose ends are $X$-complete. Then either the number of $X$-complete edges of $Q$ has the parity of $k$, or the ends of $Q$ are the only $X$-complete vertices of $C$.
--
--   **Formalization Note.** Paths and antipaths are induced and listed as vertex sequences (`IsInducedPath G`, resp. `IsInducedPath Gᶜ`); a path of length $\ell$ has $\ell+1$ vertices; vocabulary from the definition files `SPGT_Core` and `SPGT_ToolsDefs`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 61, 2.3

import Mathlib
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair

open StrongPerfectGraph.Main

namespace SPGT.Tools

theorem lemma_2_3_hole {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V)
    (hX : IsConnectedSet Gᶜ X) (C : List V) (hC : IsHole G C) (hCX : ∀ v ∈ C, v ∉ X)
    (i k : ℕ) (hi : i < C.length) (hk : k < C.length)
    (hi' : ∀ v, cyc C i 0 = some v → IsCompleteTo G v X)
    (hk' : ∀ v, cyc C i k = some v → IsCompleteTo G v X) :
    ({t | t < k ∧ ∃ u w, cyc C i t = some u ∧ cyc C i (t + 1) = some w ∧ IsCompleteTo G u X ∧
        IsCompleteTo G w X}.ncard % 2 = k % 2) ∨
      (∀ t v, t < C.length → cyc C i t = some v → IsCompleteTo G v X → t = 0 ∨ t = k) := by sorry

end SPGT.Tools
