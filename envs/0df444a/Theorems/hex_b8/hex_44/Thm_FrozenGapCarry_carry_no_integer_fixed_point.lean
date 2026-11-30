-- Prove2me | Theorems.hex_b8.hex_44.Thm_FrozenGapCarry_carry_no_integer_fixed_point
-- name    : FrozenGapCarry.carry_no_integer_fixed_point
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T01:28:58.257724+00:00
-- url     : https://prove2.me/theorems/b8448a7a-61af-53f8-9599-5f24c9c359e4
-- title:
--   Every nonconstant arrangement of two one-swap blocks has no integral fixed point
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$. For arbitrary words $P,S$ over $\{1,2\}$ put $X=P\,12\,S$ and $Y=P\,21\,S$. For every word $v$ over $\{X,Y\}$ that uses both blocks, the composite along the concatenation of the blocks of $v$ has no integer fixed point. Proof: $X,Y$ share slope $A=3^{p_0}$ and denominator $D=2^{K_0}$, and $c=B_Y-B_X=35$ times a product of powers of 2 and 3. For a mask of length $h$, $B=B_X S+cT$ with $S=\sum_j A^{h-1-j}D^j$ and $T$ the subsum over positions of $Y$, while $D^h-A^h=(D-A)S$. An integer fixed point forces $S\mid 35T$, so $35T=kS$ with $0\le k\le35$; reducing modulo $D$ forces $k\in\{0,35\}$, i.e. $T=0$ or $T=S$, so the mask is constant. This strictly contains the balanced block theorem; the method is the joint carry test of the strict-core analysis.
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapCarry
open BalancedFrozenGap
theorem carry_no_integer_fixed_point (P S : List Bool) (v : List Bool) (hT : true ∈ v) (hF : false ∈ v) :
    ¬ ∃ x : ℤ, wordMap (v.flatMap (fun b => if b then P ++ [true, false] ++ S else P ++ [false, true] ++ S)) (x : ℚ) = x := by sorry
end FrozenGapCarry
