-- Prove2me | Theorems.hex_be.hex_e3.Thm_BealCycle12_all_exponents_ge3_div_4_or_odd_prime
-- name    : BealCycle12.all_exponents_ge3_div_4_or_odd_prime
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T13:46:35.620668+00:00
-- url     : https://prove2.me/theorems/bee3d75f-9d31-54d9-9519-fa533602d999
-- title:
--   All exponents ge3 div 4 or odd prime: Theorem 1: Every integer n >= 3 is divisible either by 4 or by an odd prime p >= 3
-- statement:
--   Theorem 1: Every integer n >= 3 is divisible either by 4 or by an odd prime p >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle12.all_exponents_ge3_div_4_or_odd_prime` from `lean/BealCycle12.lean` (`ARR-2026-26MH4HDA82974SEE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete All-Exponent Unconditional Resolution of the Generalized Fermat-Beal Family x^{3r} +- y^{6m} = z^n (r, m >= 1, n >= 3), Modern Level-36 / Lemos Resolut", AIRR.SCIENCE record ARR-2026-26MH4HDA82974SEE, https://airr.science/papers/ARR-2026-26MH4HDA82974SEE/ — lean/BealCycle12.lean#L78-L106

import Definitions.hex_53.hex_40.Def_BealCycle12_974SEE

open BealCycle12

theorem BealCycle12.all_exponents_ge3_div_4_or_odd_prime (n : Nat) (hn : n >= 3) :
    (4 ∣ n) ∨ (∃ p : Nat, p >= 3 ∧ p % 2 = 1 ∧ p ∣ n ∧ ∀ d : Nat, 2 ≤ d → d < p → ¬(d ∣ p)) := by sorry
