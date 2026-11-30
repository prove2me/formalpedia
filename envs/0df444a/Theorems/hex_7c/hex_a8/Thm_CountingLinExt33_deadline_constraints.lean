-- Prove2me | Theorems.hex_7c.hex_a8.Thm_CountingLinExt33_deadline_constraints
-- name    : CountingLinExt33.deadline_constraints
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:19:31.83408+00:00
-- url     : https://prove2.me/theorems/7ca84d5d-8889-50a9-8312-1395313e2a7e
-- title:
--   §3.3 — in $P_g$ the core predecessors of $v\in B$ are still $D_v$ and the only upper constraint is the deadline
-- statement:
--   Let $P=(V,<_P)$ be a poset on $n$ elements, $B\subseteq V$ an antichain and $X=V\setminus B$ the core. For $v\in B$ let $D_v=\{x\in X:x<_Pv\}$ and $S_v=\{x\in X:v<_Px\}$, and let $\Lambda=\bigcup_vD_v$, $Y=\bigcup_vS_v$. A **pattern** $g$ selects $g(v)\in S_v$ for each $v\in B$ with $S_v\neq\varnothing$; it is **compatible** if $P$ together with the relations $g(v)<y$ ($y\in S_v\setminus\{g(v)\}$) is acyclic, and then $P_g$ is the transitive closure. Let $g$ be compatible.
--
--   1. $B$ is an antichain of $P_g$.
--   2. For every $v\in B$ the set of core predecessors of $v$ in $P_g$ is still $D_v$.
--   3. If $S_v=\varnothing$ (deadline $\infty$), then $v$ has no core successor in $P_g$.
--   4. If $S_v\neq\varnothing$, then $v<_{P_g}g(v)<_{P_g}y$ for all $y\in S_v\setminus\{g(v)\}$, and the core successors of $v$ in $P_g$ are exactly the core elements $x$ with $g(v)\le_{P_g}x$.
--
--   Hence, once all elements of $D_v$ have been placed, the only remaining constraint on $v$ in $P_g$ is that it must appear before its deadline $\delta(v)$.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §3.3, pp. 4–5 (the paragraph after the definition of $\delta$)

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem deadline_constraints (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g) :
    Antichain (patternOrder P B g hg) B ∧
    ∀ v ∈ B,
      predecessors (patternOrder P B g hg) B v = predecessors P B v ∧
      (g v = none → successors (patternOrder P B g hg) B v = ∅) ∧
      ∀ y, g v = some y →
        (patternOrder P B g hg).lt v y ∧
        (∀ z ∈ successors P B v, z ≠ y → (patternOrder P B g hg).lt y z) ∧
        ∀ x, x ∈ successors (patternOrder P B g hg) B v ↔
          x ∈ core B ∧ (patternOrder P B g hg).le y x := by sorry

end CountingLinExt33
