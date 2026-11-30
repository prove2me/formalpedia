-- Prove2me | Theorems.hex_99.hex_d0.Thm_CountingLinExt33_state_invariants
-- name    : CountingLinExt33.state_invariants
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:19:55.629261+00:00
-- url     : https://prove2.me/theorems/99d0ce73-3be6-5c13-bf00-93c3268bc3db
-- title:
--   §3.4 — the states $(I,q)$ of the deadline DP: $q_c\le M_c$, and $q_u=0$ once $u\in Y$ is placed
-- statement:
--   Let $P=(V,<_P)$ be a poset on $n$ elements, $B\subseteq V$ an antichain and $X=V\setminus B$ the core. For $v\in B$ let $D_v=\{x\in X:x<_Pv\}$ and $S_v=\{x\in X:v<_Px\}$, and let $\Lambda=\bigcup_vD_v$, $Y=\bigcup_vS_v$. A **pattern** $g$ selects $g(v)\in S_v$ for each $v\in B$ with $S_v\neq\varnothing$; it is **compatible** if $P$ together with the relations $g(v)<y$ ($y\in S_v\setminus\{g(v)\}$) is acyclic, and then $P_g$ is the transitive closure. Let $g$ be compatible, $M_u=|\{v\in B:g(v)=u\}|$ for $u\in Y$ and $M_\infty=|\{v\in B:S_v=\varnothing\}|$.
--
--   1. $M_\infty+\sum_{u\in Y}M_u=|B|$.
--   2. Every state $(I,q)$ of the deadline dynamic program satisfies: $I$ is an ideal of $Q_g=P_g[X]$; $q_c\in\{0,\dots,M_c\}$ for every deadline $c\in Y\cup\{\infty\}$; and for each $u\in Y$, if $u\in I$ then $q_u=0$.
--
--   **Formalization Note** States are the pairs reachable from the initial state. The vector $q$ is indexed by `Option (Fin n)`; its coordinates at elements outside $Y$ are $0$ on every state, which is the last clause of the Lean statement.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §3.4, p. 5 (the sentence defining $M_\infty$ and the justification of (6), "Indeed, …")

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem state_invariants (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g) :
    (patternMult B g none + ∑ u ∈ upperCore P B, patternMult B g (some u) = B.card) ∧
    ∀ st ∈ dpStates P B g hg,
      IdealOn (patternOrder P B g hg) (core B) st.1 ∧
      (∀ c : Option (Fin n), (st.2 c).val ≤ patternMult B g c) ∧
      (∀ u ∈ upperCore P B, u ∈ st.1 → (st.2 (some u)).val = 0) ∧
      (∀ x : Fin n, x ∉ upperCore P B → (st.2 (some x)).val = 0) := by sorry

end CountingLinExt33
