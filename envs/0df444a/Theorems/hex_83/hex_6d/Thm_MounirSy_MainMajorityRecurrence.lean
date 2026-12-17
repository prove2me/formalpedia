-- Prove2me | Theorems.hex_83.hex_6d.Thm_MounirSy_MainMajorityRecurrence
-- name    : MounirSy.MainMajorityRecurrence
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:29:30.792492+00:00
-- url     : https://prove2.me/theorems/836d650f-2d23-5f48-9928-5ae10ff58b70
-- title:
--   Three-column binary arrays with no strict local majority
-- statement:
--   In a three-column binary array each cell agrees with at most half its existing orthogonal neighbors. Write $a_n$ for the integer quotient of the number of such arrays by two, including $a_0=0$.
--
--   For positive $n$ there are exactly $2a_n$ valid arrays. With $a_0,a_1,a_2,a_3=0,1,4,9$,
--   $$a_{k+4}=2a_{k+3}+a_{k+1},\quad (1-2x-x^3)\sum_{n\ge0}a_nx^n=x(1+x)^2.$$
--   The proof also gives the auxiliary series $(1-x)/(1-2x-x^3)$ and recovers $a_{n+1}$ by adding two consecutive first differences of its coefficients.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/004-majority-arrays/MajorityArrays.lean#L359-L369

import Definitions.hex_0e.hex_51.Def_MounirSy_MajorityRecurrence

open PowerSeries MajorityArrays

theorem MounirSy.MainMajorityRecurrence :
    (∀ n, rawCount (n+1) = 2 * a (n+1)) ∧
    (a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 9) ∧
    (∀ k, a (k+4) = 2 * a (k+3) + a (k+1)) ∧
    ((1 - 2*X - X^3) * series a = X * (1+X)^2) ∧
    ((1 - 2*X - X^3) * series base = 1 - X) ∧
    (∀ n, a (n+1) = diff n + diff (n+1)) := by sorry
