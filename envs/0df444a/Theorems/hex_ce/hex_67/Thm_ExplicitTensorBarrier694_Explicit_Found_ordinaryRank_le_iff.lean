-- Prove2me | Theorems.hex_ce.hex_67.Thm_ExplicitTensorBarrier694_Explicit_Found_ordinaryRank_le_iff
-- name    : ExplicitTensorBarrier694.Explicit.Found.ordinaryRank_le_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:05:25.167902+00:00
-- url     : https://prove2.me/theorems/ce67d4db-5fc2-4246-8337-5f23f0d3746c
-- title:
--   Ordinary tensor rank is the least length of a decomposition into pure tensors
-- statement:
--   Let $a,b,c$ be natural numbers and let $T\in\mathbb C^a\otimes\mathbb C^b\otimes\mathbb C^c$ be a complex tensor, written as an array $T_{ijk}$. For every natural number $r$,
--
--   $$\operatorname{R}(T)\le r\iff \exists\, x_1,\dots,x_r\in\mathbb C^a,\ y_1,\dots,y_r\in\mathbb C^b,\ z_1,\dots,z_r\in\mathbb C^c\ \text{ with }\ T=\sum_{l=1}^r x_l\otimes y_l\otimes z_l .$$
--
--   Here $\operatorname{R}(T)$ is the tensor rank of $T$ as defined on the platform: the least $r$ such that $T$ is a restriction of the $r$-dimensional diagonal unit tensor $\sum_{j<r}e_j\otimes e_j\otimes e_j$, i.e. the image of that tensor under a triple of linear maps. Pure tensors $x\otimes y\otimes z$ have entries $x_iy_jz_k$; zero factors are allowed, and $r=0$ corresponds to $T=0$.
--
--   This identifies the restriction-based rank used on the platform with the decomposition rank $R(T)$ of the source (p.1), and is the basic interface for all rank and border-rank arguments in the mission.
--
--   **Formalization Note** The tensor rank is `ordinaryRank T`, defined through `MME.tensorRankObj` of the packaged tensor object; pure tensors are `pure x y z`.
-- source:
--   Lovitz, Explicit tensors beyond the linear flattening barrier, STOC 2027 submission #694, p.1 (definition of tensor rank as the least number of rank-one terms), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/694.pdf

import Mathlib
import Definitions.hex_d3.hex_a6.Def_ExplicitTensorBarrier694_Explicit_Tensors

namespace ExplicitTensorBarrier694.Explicit.Found

open ExplicitTensorBarrier694.Explicit

theorem ordinaryRank_le_iff {a b c : ℕ} (T : Tensor a b c) (r : ℕ) :
    ordinaryRank T ≤ r ↔
      ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ),
        T = ∑ l, pure (x l) (y l) (z l) := by sorry

end ExplicitTensorBarrier694.Explicit.Found
