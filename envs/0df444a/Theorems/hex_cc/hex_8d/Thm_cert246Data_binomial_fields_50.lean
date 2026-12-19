-- Prove2me | Theorems.hex_cc.hex_8d.Thm_cert246Data_binomial_fields_50
-- name    : cert246Data.binomial_fields_50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:38:40.499471+00:00
-- url     : https://prove2.me/theorems/cc8d2576-8629-5df0-8379-9bbb891564af
-- title:
--   Exact binomial fields for all 25 levels of the dimension 50 moment recurrence
-- statement:
--   For $0\leq j\leq 24$, the two consecutive $64$-bit fields starting at bit $128j$ of the packed moment coefficient table equal $\binom{49}{j}$ and $\binom{50}{j}$. The recurrence coefficient check also returns true.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/CoeffCheck.lean. Adds explicit field identities using Nat.choose.

import Definitions.hex_1c.hex_b1.Def_PG246_BinomialData
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem cert246Data.binomial_fields_50 :
    cert246Data.coeffCheck 50 24 cert246Data.coeffT = true ∧
    ∀ j : ℕ, j ≤ 24 →
      (cert246Data.coeffT / 2 ^ (128 * j)) % 2 ^ 64 = Nat.choose 49 j ∧
      (cert246Data.coeffT / 2 ^ (128 * j + 64)) % 2 ^ 64 = Nat.choose 50 j := by sorry
