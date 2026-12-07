-- Prove2me | Theorems.hex_6c.hex_00.Thm_CityGM_blum
-- name    : CityGM.blum
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:03:56.563318+00:00
-- url     : https://prove2.me/theorems/6c00891b-9144-5b85-946f-def8cb6781c0
-- title:
--   Square roots modulo a Blum integer
-- statement:
--   Let $N = pq$ with $p \neq q$ primes, $p \equiv q \equiv 3 \pmod 4$. For every $y \in \mathcal{QR}_N$, the element $s = \mathrm{CRT}\big(y^{(p+1)/4} \bmod p,\; y^{(q+1)/4} \bmod q\big)$ is a unit with $s \in \mathcal{QR}_N$ and $s^2 = y$, and it is the unique square root of $y$ lying in $\mathcal{QR}_N$. In particular squaring is a permutation of $\mathcal{QR}_N$.
-- source:
--   Blum, "Coin flipping by telephone", 1982; Katz–Lindell, Introduction to Modern Cryptography (3rd ed.), §15.4 (Goldwasser–Micali), §15.5 (Rabin), §9.2 (Chinese remaindering)

import Mathlib
import Definitions.hex_db.hex_cd.Def_CityGM

namespace CityGM
theorem blum (k : BlumKey) (y : (ZMod k.N)ˣ) (hy : IsSquare y) :
    ∃ s : (ZMod k.N)ˣ, (s : ZMod k.N) = blumSqrt k (y : ZMod k.N) ∧ IsSquare s ∧ s ^ 2 = y ∧
      ∀ t : (ZMod k.N)ˣ, IsSquare t → t ^ 2 = y → t = s := by sorry
end CityGM
