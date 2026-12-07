-- Prove2me | Theorems.hex_80.hex_d5.Thm_CityGM_sqrt_four
-- name    : CityGM.sqrt_four
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:03:54.161643+00:00
-- url     : https://prove2.me/theorems/80d5c00d-2810-5e64-8da3-c744929f3588
-- title:
--   Squaring mod $pq$ is 4-to-1
-- statement:
--   Let $N = pq$ with $p \neq q$ odd primes. Every quadratic residue $y \in \mathcal{QR}_N$ has exactly four square roots in $(\mathbb Z/N)^\times$: $|\{r \in (\mathbb Z/N)^\times : r^2 = y\}| = 4$.
-- source:
--   Rabin, "Digitalized signatures and public-key functions as intractable as factorization", MIT/LCS/TR-212, 1979

import Mathlib
import Definitions.hex_db.hex_cd.Def_CityGM

namespace CityGM
theorem sqrt_four (k : Key) (y : (ZMod k.N)ˣ) (hy : IsSquare y) :
    (Finset.univ.filter (fun r : (ZMod k.N)ˣ => r ^ 2 = y)).card = 4 := by sorry
end CityGM
