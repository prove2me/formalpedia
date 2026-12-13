-- Prove2me | Theorems.hex_af.hex_87.Thm_Erdos1056_prime_p
-- name    : Erdos1056.prime_p
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:57.009726+00:00
-- url     : https://prove2.me/theorems/af87be84-760a-50fa-a1d1-ea5f84c5f92f
-- title:
--   34614961 is prime
-- statement:
--   $p = 34614961$ is prime.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum.Prime
import Definitions.hex_5f.hex_9a.Def_Erdos1056

theorem Erdos1056.prime_p : Nat.Prime 34614961 := by sorry
