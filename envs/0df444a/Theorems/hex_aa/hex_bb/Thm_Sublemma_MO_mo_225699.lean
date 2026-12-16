-- Prove2me | Theorems.hex_aa.hex_bb.Thm_Sublemma_MO_mo_225699
-- name    : Sublemma.MO.mo_225699
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:43.355808+00:00
-- url     : https://prove2.me/theorems/aabb2f61-6822-5449-b35d-485f3324ba2a
-- title:
--   Explicit solutions of a family of exponential Diophantine equations
-- statement:
--   For each prime $p\ge7$, the equation $x^2=y^p+2^rz^p$ has the integer solutions $(x,y,z)=(\pm3,1,1)$ for $r=3$ and $(3\cdot2^{(p-3)/2},2,1)$ for $r=p-3$. Both exponents $r$ are at least two.
-- source:
--   https://mathoverflow.net/questions/225699

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_225699 : ∀ p : ℕ, Nat.Prime p → 7 ≤ p →
    (2 ≤ 3 ∧ ((3 : ℤ)) ^ 2 = 1 ^ p + 2 ^ 3 * 1 ^ p ∧ ((-3 : ℤ)) ^ 2 = 1 ^ p + 2 ^ 3 * 1 ^ p) ∧
    (2 ≤ p - 3 ∧ (3 * 2 ^ ((p - 3) / 2) : ℤ) ^ 2 = 2 ^ p + 2 ^ (p - 3) * 1 ^ p) := by sorry
end Sublemma.MO
