-- Prove2me | Theorems.hex_cb.hex_df.Thm_LefebvreVariations_beal_bases_le_1000_exponents_le_40
-- name    : LefebvreVariations.beal_bases_le_1000_exponents_le_40
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:31:03.754661+00:00
-- url     : https://prove2.me/theorems/cbdf9b74-e6c7-4cd5-b1b7-88f9149e60c7
-- title:
--   Lefebvre's variations, No. 305 — on a theme by Beal: Beal's conjecture holds for bases at most 1000 and exponents between 3 and 40
-- statement:
--   Let $a,b,c\in\{1,\dots,1000\}$ and $x,y,z\in\{3,\dots,40\}$. If
--   $$
--   a^{x}+b^{y}=c^{z},
--   $$
--   then $\gcd(a,b,c)>1$.
--
--   Beal's conjecture asserts this for all positive integers $a,b,c$ and all exponents $x,y,z\ge 3$. The statement above is the finite window of bases up to $1000$ and exponents up to $40$; it was checked by exhaustive enumeration (there is no solution with $\gcd(a,b,c)=1$ in this window).
--
--   **Formalization Note** `a b c x y z : ℕ` with `0 < a, b, c ≤ 1000` and `3 ≤ x, y, z ≤ 40`; the conclusion is `1 < Nat.gcd (Nat.gcd a b) c`, exactly as in the parent. Note that the bound `c ≤ 1000` is a hypothesis, so large values of `c^z` are not excluded by the window except through it.
--
--   **Why this is a variation.** Variation on beal_conjecture (Open): a^x + b^y = c^z with exponents >= 3 forces gcd(a,b,c) > 1, played on the finite window a,b,c <= 1000 and 3 <= x,y,z <= 40. It is a formal special case of the parent (same statement plus upper bounds); the parent is open for unbounded bases and exponents.
--    Note: Beal's conjecture is verified in the literature on far larger windows; here, exhaustive enumeration (990 solutions of a^x+b^y=c^z in the window, all with a common factor) was re-run independently for this window. The platform parent states 3 <= x, y, z and a, b, c > 0, exactly matching this statement without the bounds.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   A. Beal's conjecture (offered with a prize in 1997; see R. D. Mauldin, A generalization of Fermat's last theorem: the Beal conjecture and prize problem, Notices AMS 44 (1997); cited from memory). The window statement was verified by exhaustive enumeration by the scout (all a<=b<=1000, 3<=x,y<=40, matching c<=1000, 3<=z<=40): no solution with gcd(a,b,c)=1.

import Mathlib

namespace LefebvreVariations

/-- Beal's conjecture in a finite window: if a^x + b^y = c^z with 1 <= a, b, c <= 1000 and 3 <= x, y, z <= 40, then a, b, c have a common factor greater than 1.
-/
theorem beal_bases_le_1000_exponents_le_40 (a b c x y z : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha1 : a ≤ 1000) (hb1 : b ≤ 1000) (hc1 : c ≤ 1000)
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (hx1 : x ≤ 40) (hy1 : y ≤ 40) (hz1 : z ≤ 40)
    (heq : a ^ x + b ^ y = c ^ z) :
    1 < Nat.gcd (Nat.gcd a b) c := by
  sorry

end LefebvreVariations
