-- Prove2me | Theorems.hex_80.hex_8a.Thm_MounirSy_MainHannaDiagonal
-- name    : MounirSy.MainHannaDiagonal
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:30:01.302494+00:00
-- url     : https://prove2.me/theorems/808a8130-bfb9-5dff-b420-44e1b435ff9b
-- title:
--   Mathar’s recurrence and differential equation for Hanna’s diagonal sum
-- statement:
--   The sequence $a_n=\sum_{k=0}^n\binom{n+k}k\binom{n+k}{n-k}$ starts with $1,3,16,95$. For $n\ge4$ it satisfies
--   $$45n(n-1)a_n-2(157n-66)(n-1)a_{n-1}+12(-3n^2+21n-26)a_{n-2}-2(14n+3)(n-2)a_{n-3}-4(2n-5)(n-3)a_{n-4}=0.$$
--   The corresponding second-order operator annihilates its ordinary generating function.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/005-hanna-diagonal/HannaDiagonal.lean#L276-L289

import Definitions.hex_3d.hex_4e.Def_MounirSy_HannaDiagonal

open HannaDiagonal

theorem MounirSy.MainHannaDiagonal :
    (a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 16 ∧ a 3 = 95) ∧
    (∀ m : ℕ, let n : ℚ := m+4
      45*n*(n-1)*a (m+4) - 2*(157*n-66)*(n-1)*a (m+3) +
      12*(-3*n^2+21*n-26)*a (m+2) - 2*(14*n+3)*(n-2)*a (m+1) -
      4*(2*n-5)*(n-3)*a m = 0) ∧
    operatorOn series = 0 := by sorry
