-- Prove2me | Theorems.hex_98.hex_ae.Thm_SPGT_S14_crst_13_6_long
-- name    : SPGT.S14.crst_13_6_long
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:43.882805+00:00
-- url     : https://prove2.me/theorems/98ae3764-c67e-541f-a785-154c2b242d0e
-- title:
--   CRST 13.6: no leaps for long odd paths in $F_5$
-- statement:
--   Let $G\in F_5$, let $P$ be an induced path of $G$ of odd length at least $5$, and let $X\subseteq V(G)\setminus V(P)$ be anticonnected such that both ends of $P$ are $X$-complete. Then some edge of $P$ is $X$-complete (that is, it is impossible that no edge of $P$ has both ends $X$-complete).
--
--   This is the case of length $\ge 5$ of CRST 13.6: by the Roussel–Rubio lemma $X$ would otherwise contain a leap $u,v$, and the paths $p_1$-$v$, $u$-$p_n$, $p_2$-$\cdots$-$p_{n-1}$ would form a long prism.
--
--   **Formalization Note.** Cubes, attachments and the minor/major shapes are the definitions of `SPGT_S14_Cube`; $F_5$ and the double diamond are from `SPGT_Core`; proper 2-joins and balanced skew partitions are the mission's `StrongPerfectGraph.Main` definitions.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, p. 154, Theorem 13.6

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S14

theorem crst_13_6_long {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F5 G) (X : Set V) (hX : IsConnectedSet Gᶜ X) (P : List V) (hP : IsInducedPath G P)
    (hodd : Odd (P.length - 1)) (hlong : 6 ≤ P.length) (hdisj : ∀ v ∈ P, v ∉ X)
    (hends : ∀ v, (P.head? = some v ∨ P.getLast? = some v) → IsCompleteTo G v X)
    (hedge : ∀ (i : ℕ) (u w : V), P[i]? = some u → P[i + 1]? = some w →
      ¬ (IsCompleteTo G u X ∧ IsCompleteTo G w X)) : False := by sorry

end SPGT.S14
