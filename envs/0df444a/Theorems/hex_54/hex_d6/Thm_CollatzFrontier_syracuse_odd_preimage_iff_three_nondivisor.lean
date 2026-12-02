-- Prove2me | Theorems.hex_54.hex_d6.Thm_CollatzFrontier_syracuse_odd_preimage_iff_three_nondivisor
-- name    : CollatzFrontier.syracuse_odd_preimage_iff_three_nondivisor
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:59:09.281426+00:00
-- url     : https://prove2.me/theorems/54d60bed-044d-5d23-b2f7-4f659af24afe
-- title:
--   Odd Syracuse preimages exist exactly off the multiples of three
-- statement:
--   An odd m has an odd Syracuse preimage exactly when m is not divisible by 3. If 3 | m, the identity 2^v T(n) = 3n+1 would force 3 | 1. If m ≡ 1 mod 3 use v=2, if m ≡ 2 mod 3 use v=1, giving the explicit preimage (2^v m - 1)/3.
-- source:
--   Corollary of the Syracuse preimage characterization and the exact factorisation identity.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- An odd integer `m` is in the image of the Syracuse map on odd inputs iff `3 ∤ m`. The forward direction uses the exact identity `2^v * T(n) = 3n+1`; the reverse direction constructs the preimage explicitly. Structural, no enumeration. -/
theorem syracuse_odd_preimage_iff_three_nondivisor (m : ℕ) (hmodd : Odd m) :
    (∃ n : ℕ, Odd n ∧ syracuseStep n = m) ↔ m % 3 ≠ 0 := by sorry
end CollatzFrontier
