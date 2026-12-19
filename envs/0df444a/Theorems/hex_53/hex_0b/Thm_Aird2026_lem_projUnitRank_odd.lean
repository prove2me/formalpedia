-- Prove2me | Theorems.hex_53.hex_0b.Thm_Aird2026_lem_projUnitRank_odd
-- name    : Aird2026.lem_projUnitRank_odd
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T19:22:24.358302+00:00
-- url     : https://prove2.me/theorems/530bcdea-0a76-5e17-a5b9-0c81b7054802
-- title:
--   Rank of U/U^n for odd n
-- statement:
--   For odd n >= 3 and m >= 2, the rank of Z_m^x / (Z_m^x)^n equals the maximum over primes q dividing n of c_q(m) = #{p | m prime, p = 1 mod q} + [q^2 | m].
-- source:
--   child lemma of Aird2026.cor_proj_comparison_odd

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

theorem Aird2026.lem_projUnitRank_odd (n m : ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m) (ho : Odd n) :
    Aird2026.projUnitRank n m = n.primeFactors.sup (fun q => Aird2026.cq q m) := by sorry
