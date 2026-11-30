-- Prove2me | Theorems.hex_a8.hex_dc.Thm_ExplicitTensorBarrier694_Explicit_Found_borderRank_le_iff
-- name    : ExplicitTensorBarrier694.Explicit.Found.borderRank_le_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:05:07.094864+00:00
-- url     : https://prove2.me/theorems/a8dc7ae2-e4f3-5169-9a1b-be3e69434eeb
-- title:
--   Border rank at most r means lying in the closure of rank at most r tensors
-- statement:
--   Let $a,b,c$ be natural numbers, $T\in\mathbb C^a\otimes\mathbb C^b\otimes\mathbb C^c$ and $r\in\mathbb N$. Then
--
--   $$\underline{\operatorname R}(T)\le r\iff T\in\overline{\{S:\operatorname R(S)\le r\}},$$
--
--   where the closure is taken in the usual (product) topology on complex arrays, and $\operatorname R$ denotes tensor rank.
--
--   The border rank is defined as the least $r$ for which the right-hand side holds; this lemma records that the infimum is attained and that the condition is monotone in $r$, so that $\{T:\underline{\operatorname R}(T)\le r\}=\sigma_r$ is a closed set. This is the form in which limits are used in Proposition 2.3 and Lemma 2.4 of the source.
--
--   **Formalization Note** `borderRank T` is the natural-number infimum `sInf {r | T ∈ closure {S | ordinaryRank S ≤ r}}`.
-- source:
--   Lovitz, Explicit tensors beyond the linear flattening barrier, STOC 2027 submission #694, p.1 (definition of border rank and of sigma_r), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/694.pdf

import Mathlib
import Definitions.hex_d3.hex_a6.Def_ExplicitTensorBarrier694_Explicit_Tensors

namespace ExplicitTensorBarrier694.Explicit.Found

open ExplicitTensorBarrier694.Explicit

theorem borderRank_le_iff {a b c : ℕ} (T : Tensor a b c) (r : ℕ) :
    borderRank T ≤ r ↔ T ∈ closure {S : Tensor a b c | ordinaryRank S ≤ r} := by sorry

end ExplicitTensorBarrier694.Explicit.Found
