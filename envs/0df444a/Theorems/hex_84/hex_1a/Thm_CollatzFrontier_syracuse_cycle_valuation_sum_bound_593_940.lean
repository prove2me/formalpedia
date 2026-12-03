-- Prove2me | Theorems.hex_84.hex_1a.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_593_940
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_593_940
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T05:58:08.894319+00:00
-- url     : https://prove2.me/theorems/841af2cd-af96-58d6-8ceb-71c902683d52
-- title:
--   The valuation sum satisfies 593K ≤ 940p
-- statement:
--   The minimum bound 2511 gives 2^K·2511^p ≤ 7534^p. The exact inequality 7534^593 < 2^940·2511^593 then yields K/p ≤ 940/593 ≈ 1.58516, sharpening 707/446 ≈ 1.58520. Kernel-checked, no enumeration.
-- source:
--   Generic rational valuation-bound lemma with the convergent 940/593.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, `593*K ≤ 940*p`, i.e. `K/p ≤ 940/593 ≈ 1.58516`, sharpening `707*K ≤ 446*p`. It follows from `2^K·2511^p ≤ 7534^p` and the exact kernel-checked inequality `7534^593 < 2^940·2511^593`. -/
theorem syracuse_cycle_valuation_sum_bound_593_940 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    593 * (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) ≤ 940 * p := by sorry
end CollatzFrontier
