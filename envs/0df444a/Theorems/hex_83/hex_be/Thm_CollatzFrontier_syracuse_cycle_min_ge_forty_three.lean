-- Prove2me | Theorems.hex_83.hex_be.Thm_CollatzFrontier_syracuse_cycle_min_ge_forty_three
-- name    : CollatzFrontier.syracuse_cycle_min_ge_forty_three
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T01:02:07.814226+00:00
-- url     : https://prove2.me/theorems/83be3c0b-6f13-5ab3-8075-8e984c59a3ac
-- title:
--   A nontrivial cycle minimum is at least 43
-- statement:
--   The minimum m of a nontrivial Syracuse cycle must have v₂(3m+1)=1: if the valuation were ≥2, then syracuseStep m ≤ (3m+1)/4 < m (since m > 1), contradicting minimality. The mod-8 classification then gives m ≡ 3 or 7 (mod 8), so with the earlier m ≥ 41 bound we get m ≥ 43.
-- source:
--   Minimality plus mod-8 valuation classification.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle has v₂(3m+1)=1 (a larger valuation would force syracuseStep m < m), hence m ≡ 3 or 7 (mod 8). Combined with m ≥ 41 this gives m ≥ 43. -/
theorem syracuse_cycle_min_ge_forty_three (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 43 ≤ m := by sorry
end CollatzFrontier
