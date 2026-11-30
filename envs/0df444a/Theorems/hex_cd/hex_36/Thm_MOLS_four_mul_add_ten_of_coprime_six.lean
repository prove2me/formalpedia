-- Prove2me | Theorems.hex_cd.hex_36.Thm_MOLS_four_mul_add_ten_of_coprime_six
-- name    : MOLS.four_mul_add_ten_of_coprime_six
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T06:22:00.820183+00:00
-- url     : https://prove2.me/theorems/cd36b6fc-94a3-5f57-9783-7ab741725bd1
-- title:
--   Orthogonal Latin squares at orders 4m + 10 with m coprime to 6
-- statement:
--   Let $m$ be an integer with $m\ge 10$ and $\gcd(6,m)=1$. There exist two orthogonal Latin squares of order $4m+10$. A five-column transversal array comes from the linear forms $r,c,r+c,r+2c,r+3c$ modulo $m$. Keep ten symbols in the fifth column, fill the groups with the order-$m$ and order-ten pairs, and fill the four- and five-point blocks with idempotent pairs. The formalization specializes the construction of Bose, Shrikhande and Parker, with substantial OpenAI Codex assistance under Alexander Richard Towell’s direction.
-- source:
--   R. C. Bose, S. S. Shrikhande and E. T. Parker, Further Results on the Construction of Mutually Orthogonal Latin Squares and the Falsity of Euler’s Conjecture, https://doi.org/10.4153/CJM-1960-016-5, Theorem 8(ii) and Example (9), p. 198; specialization k=4, x=10 with a linear transversal array.

import Mathlib
import Definitions.hex_f7.hex_0d.Def_MOLS

theorem MOLS.four_mul_add_ten_of_coprime_six {m : ℕ} (bm : 10 ≤ m) (coprime : Nat.Coprime 6 m) :
    Nonempty (MOLS (4*m+10)) := by sorry
