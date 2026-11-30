-- Prove2me | Theorems.hex_57.hex_78.Thm_CountingLinExt33_eq_5
-- name    : CountingLinExt33.eq_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:18:39.650686+00:00
-- url     : https://prove2.me/theorems/57785c51-9beb-5774-a3f6-638374c301ad
-- title:
--   (5) — $L(P)=\bigsqcup_{g\ \mathrm{compatible}}L(P_g)$
-- statement:
--   Let $P=(V,<_P)$ be a poset on $n$ elements, $B\subseteq V$ an antichain and $X=V\setminus B$ the core. For $v\in B$ let $D_v=\{x\in X:x<_Pv\}$ and $S_v=\{x\in X:v<_Px\}$, and let $\Lambda=\bigcup_vD_v$, $Y=\bigcup_vS_v$. A **pattern** $g$ selects $g(v)\in S_v$ for each $v\in B$ with $S_v\neq\varnothing$; it is **compatible** if $P$ together with the relations $g(v)<y$ ($y\in S_v\setminus\{g(v)\}$) is acyclic, and then $P_g$ is the transitive closure.
--
--   1. Every linear extension $\pi\in L(P)$ induces a unique compatible pattern: there is exactly one compatible $g$ such that $\pi$ places $g(v)$ first among $S_v$ for every $v\in B$ with $S_v\neq\varnothing$.
--   2. For any compatible pattern $g$, a permutation lies in $L(P_g)$ if and only if it belongs to $L(P)$ and places $g(v)$ first among $S_v$ for every $v\in B$ with $S_v\neq\varnothing$.
--   3. Consequently $L(P)=\bigsqcup_{g\text{ compatible}}L(P_g)$, and
--   $$e(P)=\sum_{g\text{ compatible}}e(P_g).$$
--
--   **Formalization Note** Linear extensions of every order on $V$ are bijections $V\to\{0,\dots,n-1\}$, so $L(P)$ and all $L(P_g)$ are subsets of one type.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), equation (5), p. 4, and the two sentences before it; valid for any antichain (§4, p. 7)

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem eq_5 (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n)) (hB : Antichain P B) :
    (∀ π ∈ @FCP.Order.LinearExtensions (Fin n) _ P,
        ∃! g : Fin n → Option (Fin n), Compatible P B g ∧ PlacesFirst P B g π) ∧
    (∀ (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
        (π : Fin n ≃ Fin (Fintype.card (Fin n))),
        π ∈ @FCP.Order.LinearExtensions (Fin n) _ (patternOrder P B g hg) ↔
          π ∈ @FCP.Order.LinearExtensions (Fin n) _ P ∧ PlacesFirst P B g π) ∧
    extensionCount P =
      patternSum P B (fun g hg => extensionCount (patternOrder P B g hg)) := by sorry

end CountingLinExt33
