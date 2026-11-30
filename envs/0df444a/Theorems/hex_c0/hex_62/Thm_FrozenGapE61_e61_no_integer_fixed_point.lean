-- Prove2me | Theorems.hex_c0.hex_62.Thm_FrozenGapE61_e61_no_integer_fixed_point
-- name    : FrozenGapE61.e61_no_integer_fixed_point
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T01:18:25.660683+00:00
-- url     : https://prove2.me/theorems/c06204e6-7ce3-5d94-ba65-c8355d309a8e
-- title:
--   Two balanced blocks with distinct intercepts modulo 61 cannot close when t = 2 mod 4
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$. Let $X,Y$ be words of length $2t$ over $\{1,2\}$, each containing exactly $t$ letters $2$, with $t\equiv2\pmod 4$. Each block composite is $x\mapsto(A_0x+B)/D_0$ with $A_0=3^{17t}$, $D_0=2^{27t}$ and integer intercept $B=D_0\cdot F_w(0)$. If $B_X\not\equiv B_Y\pmod{61}$, then the composite along $XY$ has no integer fixed point. Proof: the composite along $XY$ is $x\mapsto(A_0^2x+A_0B_X+D_0B_Y)/D_0^2$, and an integer fixed point requires $D_0^2-A_0^2\mid A_0B_X+D_0B_Y$. For $t\equiv2\pmod4$ the prime $61$ divides $D_0+A_0$ (orders of $2$ and $3$ modulo $61$ are $60$ and $10$), so $A_0\equiv-D_0$ and the condition gives $D_0(B_Y-B_X)\equiv0\pmod{61}$, a contradiction since $D_0$ is a unit.
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapE61
open BalancedFrozenGap
theorem e61_no_integer_fixed_point (t : ℕ) (ht : t % 4 = 2) (X Y : List Bool)
    (hXl : X.length = 2 * t) (hXc : (X.filter id).length = t)
    (hYl : Y.length = 2 * t) (hYc : (Y.filter id).length = t)
    (hres : (((2 : ℚ) ^ (27 * t) * wordMap X 0).num : ZMod 61) ≠
      (((2 : ℚ) ^ (27 * t) * wordMap Y 0).num : ZMod 61)) :
    ¬ ∃ z : ℤ, wordMap (X ++ Y) (z : ℚ) = z := by sorry
end FrozenGapE61
