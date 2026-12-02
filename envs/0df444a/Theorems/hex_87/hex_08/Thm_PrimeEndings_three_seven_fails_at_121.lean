-- Prove2me | Theorems.hex_87.hex_08.Thm_PrimeEndings_three_seven_fails_at_121
-- name    : PrimeEndings.three_seven_fails_at_121
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:15:58.826969+00:00
-- url     : https://prove2.me/theorems/8708f93e-211f-5dc1-8f0e-4f54ff83d532
-- title:
--   121 is the first failure of 3 and 7
-- statement:
--   $121$ ends in $1$, is divisible by neither $3$ nor $7$, and is not prime ($121=11^2$).
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean, `three_seven_fails_at_121`

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings
theorem three_seven_fails_at_121 :
    121 % 10 = 1 ∧ ¬ 3 ∣ 121 ∧ ¬ 7 ∣ 121 ∧ ¬ Nat.Prime 121 := by sorry
end PrimeEndings
