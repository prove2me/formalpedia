-- Prove2me | Theorems.hex_78.hex_3e.Thm_FrozenGapRotation_rotation_invariant
-- name    : FrozenGapRotation.rotation_invariant
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T01:07:02.914495+00:00
-- url     : https://prove2.me/theorems/783eed19-be2d-5f8d-b76c-7230aa249660
-- title:
--   Integral closure of frozen-gap words is rotation invariant
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$. For words $u,v$ over $\{1,2\}$, the composite along $uv$ has an integer fixed point if and only if the composite along $vu$ does. Writing composites as $x\mapsto(Ax+B)/D$, one has $B(uv)=A_vB_u+D_uB_v$; the slopes and denominators are powers of 3 and 2, hence units modulo $D-A$, and $D-A$ is the same for $uv$ and $vu$, so divisibility of the intercept by $D-A$ transfers between the two rotations.
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapRotation
open BalancedFrozenGap
theorem rotation_invariant (u v : List Bool) :
    (∃ x : ℤ, wordMap (u ++ v) (x : ℚ) = x) ↔ (∃ y : ℤ, wordMap (v ++ u) (y : ℚ) = y) := by sorry
end FrozenGapRotation
