-- Prove2me | Theorems.hex_90.hex_01.Thm_PvsNP_PureTwoScan_first_scheduled_acceptance_and_total_payload
-- name    : PvsNP.PureTwoScan.first_scheduled_acceptance_and_total_payload
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T07:36:51.666076+00:00
-- url     : https://prove2.me/theorems/9001f1bf-71e1-5e40-bf1a-d9d626ee0c15
-- title:
--   Exact first acceptance and total word length on the pure power-of-two schedule
-- statement:
--   Suppose a probe is empty except at lengths one less than a power of two, and every word it returns has the probed length. For any Boolean acceptance test and raw length limit, the exponent scan returns exactly the accepted word of smallest length up to that limit. It returns none precisely when all available words up to that limit fail. The sum of all scheduled candidate lengths through the limit is at most twice the limit plus two.
-- source:
--   Recorded native timing diagonal, https://prove2.me/theorems/c3c13f23-ea79-592a-a993-b2f939db137a .

import Definitions.hex_17.hex_0a.Def_PvsNP_PureTwoScan

set_option autoImplicit false

open PvsNP.PureTwoScan

theorem PvsNP.PureTwoScan.first_scheduled_acceptance_and_total_payload (probe : ℕ → Option (List Bool)) (valid : ValidProbe probe)
    (accept : List Bool → Bool) (limit : ℕ) :
    (∀ v, firstHit probe accept limit = some v ↔
      v.length ≤ limit ∧ probe v.length = some v ∧ accept v = true ∧
        ∀ n < v.length, ∀ w, probe n = some w → ¬ accept w = true) ∧
    (firstHit probe accept limit = none ↔
      ∀ n ≤ limit, ∀ v, probe n = some v → accept v = false) ∧
    ((List.range ((limit+1).log2+1)).map pureLength).sum ≤ 2*(limit+1) := by sorry
