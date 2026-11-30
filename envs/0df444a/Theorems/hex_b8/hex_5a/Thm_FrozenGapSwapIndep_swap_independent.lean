-- Prove2me | Theorems.hex_b8.hex_5a.Thm_FrozenGapSwapIndep_swap_independent
-- name    : FrozenGapSwapIndep.swap_independent
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T00:58:15.526125+00:00
-- url     : https://prove2.me/theorems/b85a7160-97e3-5377-927d-0f6f834f6004
-- title:
--   Words differing by one adjacent interchange cannot both close
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$. For arbitrary words $P,S$ over $\{1,2\}$, the composites along $P\,12\,S$ and $P\,21\,S$ cannot both have an integer fixed point. Writing a composite as $x\mapsto(Ax+B)/D$, both words have the same $D-A=2^K-3^p$, while their intercepts differ by $35\cdot2^{11}3^3$ times a power of 2 and of 3; so if both closed, $2^K-3^p$ would divide $35$, contradicting $|2^K-3^p|>35$. The ordinary-map analogue is due to Mahler (rStation 4, Lemma 2 and Corollary 1).
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapSwapIndep
open BalancedFrozenGap
theorem swap_independent (P S : List Bool) :
    ¬ ((∃ x : ℤ, wordMap (P ++ [false, true] ++ S) (x : ℚ) = x) ∧
      (∃ y : ℤ, wordMap (P ++ [true, false] ++ S) (y : ℚ) = y)) := by sorry
end FrozenGapSwapIndep
