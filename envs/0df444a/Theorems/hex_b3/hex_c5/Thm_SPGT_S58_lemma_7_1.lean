-- Prove2me | Theorems.hex_b3.hex_c5.Thm_SPGT_S58_lemma_7_1
-- name    : SPGT.S58.lemma_7_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:32:16.238527+00:00
-- url     : https://prove2.me/theorems/b3c51fb8-196c-57e6-b4e5-a46e06904ccc
-- title:
--   CRST 7.1: three tracks between adjacent vertices of a 3-connected graph
-- statement:
--   Let $J$ be a 3-connected graph, let $c_1c_2$ be an edge of $J$, and let $e=c_1x_1$ and $f=c_1x_2$ be two further distinct edges of $J$ at $c_1$, different from $c_1c_2$ (so $x_1\neq x_2$ and $x_1,x_2\neq c_2$). Then there are tracks (paths) $T_1,T_2$ of $J$ from $c_1$ to $c_2$ such that
--
--   1. the first edge of $T_1$ is $e$ and the first edge of $T_2$ is $f$;
--   2. $T_1$ and $T_2$ are vertex-disjoint except for their common ends $c_1,c_2$.
--
--   Together with the one-edge track $c_1c_2$ this gives three tracks from $c_1$ to $c_2$, pairwise disjoint except for their ends, with first edges $c_1c_2,e,f$. In an appearance $L(H)$ of $J$ these tracks yield prisms of $L(H)$, which is how 7.1 is used in the rung-replacement argument of CRST 7.5.
--
--   **Formalization Note** Tracks are duplicate-free lists of vertices with consecutive entries adjacent; the first edge of $T_i$ is encoded by its second entry $T_i[1]$.
-- source:
--   Chudnovsky–Robertson–Seymour–Thomas, The strong perfect graph theorem, Ann. Math. 164 (2006), §7, statement 7.1, p. 92

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph

open SPGT

namespace SPGT.S58

theorem lemma_7_1 {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J)
    (c₁ c₂ x₁ x₂ : W) (hc : J.Adj c₁ c₂) (h₁ : J.Adj c₁ x₁) (h₂ : J.Adj c₁ x₂) (hx : x₁ ≠ x₂)
    (hx₁ : x₁ ≠ c₂) (hx₂ : x₂ ≠ c₂) :
    ∃ T₁ T₂ : List W, IsTrackIn J T₁ ∧ IsTrackIn J T₂ ∧
      T₁.head? = some c₁ ∧ T₂.head? = some c₁ ∧ T₁[1]? = some x₁ ∧ T₂[1]? = some x₂ ∧
      T₁.getLast? = some c₂ ∧ T₂.getLast? = some c₂ ∧
      ∀ z ∈ T₁, z ∈ T₂ → z = c₁ ∨ z = c₂ := by sorry

end SPGT.S58
