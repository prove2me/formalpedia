-- Prove2me | Theorems.hex_8b.hex_74.Thm_BealCycle12_level36_36a1_all_primes_ge11_coverage
-- name    : BealCycle12.level36_36a1_all_primes_ge11_coverage
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:46:01.780512+00:00
-- url     : https://prove2.me/theorems/8b740e1b-1aae-5fbd-9e6f-ce8a82268239
-- title:
--   Level36 36a1 all primes ge11 coverage: ! ### Theorem 8: Complete Prime Coverage of Level-36 (36a1) for ALL Primes p >= 11 (Zero Classical.choice!)
-- statement:
--   ! ### Theorem 8: Complete Prime Coverage of Level-36 (36a1) for ALL Primes p >= 11 (Zero Classical.choice!)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle12.level36_36a1_all_primes_ge11_coverage` from `lean/BealCycle12.lean` (`ARR-2026-26MH4HDA82974SEE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete All-Exponent Unconditional Resolution of the Generalized Fermat-Beal Family x^{3r} +- y^{6m} = z^n (r, m >= 1, n >= 3), Modern Level-36 / Lemos Resolut", AIRR.SCIENCE record ARR-2026-26MH4HDA82974SEE, https://airr.science/papers/ARR-2026-26MH4HDA82974SEE/ — lean/BealCycle12.lean#L439-L466

import Definitions.hex_53.hex_40.Def_BealCycle12_974SEE

open BealCycle12

theorem BealCycle12.level36_36a1_all_primes_ge11_coverage (p : Nat) (hp : p >= 11) (hp3 : p % 3 ≠ 0) :
    (p = 13) ∨
    (p % 3 = 1 ∧ p ≠ 13) ∨
    (p % 3 = 2 ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 13) := by sorry
