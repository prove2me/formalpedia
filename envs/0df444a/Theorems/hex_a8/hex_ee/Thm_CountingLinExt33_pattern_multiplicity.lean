-- Prove2me | Theorems.hex_a8.hex_ee.Thm_CountingLinExt33_pattern_multiplicity
-- name    : CountingLinExt33.pattern_multiplicity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:18:52.249255+00:00
-- url     : https://prove2.me/theorems/a8eebae8-6b23-52bd-ab7a-9e637d72f55d
-- title:
--   §3.2 — a compatible pattern is determined by its multiplicity vector $(M_y)_{y\in Y}$
-- statement:
--   Let $P=(V,<_P)$ be a poset on $n$ elements, $B\subseteq V$ an antichain and $X=V\setminus B$ the core. For $v\in B$ let $D_v=\{x\in X:x<_Pv\}$ and $S_v=\{x\in X:v<_Px\}$, and let $\Lambda=\bigcup_vD_v$, $Y=\bigcup_vS_v$. A **pattern** $g$ selects $g(v)\in S_v$ for each $v\in B$ with $S_v\neq\varnothing$; it is **compatible** if $P$ together with the relations $g(v)<y$ ($y\in S_v\setminus\{g(v)\}$) is acyclic, and then $P_g$ is the transitive closure.
--
--   Every compatible pattern $g$ is uniquely determined by the multiplicity vector
--   $$M_y=|\{v\in B: g(v)=y\}|\qquad(y\in Y):$$
--   two compatible patterns with the same multiplicity vector are equal.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §3.2, p. 4 (the paragraph after Lemma 4)

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem pattern_multiplicity (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g g' : Fin n → Option (Fin n))
    (hg : Compatible P B g) (hg' : Compatible P B g')
    (hM : ∀ y ∈ upperCore P B, patternMult B g (some y) = patternMult B g' (some y)) :
    g = g' := by sorry

end CountingLinExt33
