-- Prove2me | Theorems.hex_8d.hex_30.Thm_CollatzFrontier_syracuse_ascent_mod_four_classification
-- name    : CollatzFrontier.syracuse_ascent_mod_four_classification
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:37:58.806174+00:00
-- url     : https://prove2.me/theorems/8d304644-c742-5cc3-8827-f9e5e310cefc
-- title:
--   Syracuse ascent/descent is decided by the input mod 4
-- statement:
--   For odd n > 1, the Syracuse step T(n) = (3n+1)/2^v₂(3n+1) satisfies T(n) > n iff n ≡ 3 mod 4, and T(n) < n iff n ≡ 1 mod 4. This is a structural classification of ascent and descent by the two-adic valuation of 3n+1, proved by elementary arithmetic rather than by checking residue classes.
-- source:
--   Derived from the accelerated Collatz (Syracuse) map and its 2-adic valuation.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- Structural classification: for an odd `n > 1`, the accelerated (Syracuse) step strictly increases `n` exactly when `n ≡ 3 (mod 4)`, and strictly decreases it exactly when `n ≡ 1 (mod 4)`. Pure arithmetic: no enumeration of residues or orbits. -/
theorem syracuse_ascent_mod_four_classification (n : ℕ) (hnodd : Odd n) (hn1 : 1 < n) :
    (n < syracuseStep n ↔ n % 4 = 3) ∧
    (syracuseStep n < n ↔ n % 4 = 1) := by sorry
end CollatzFrontier
