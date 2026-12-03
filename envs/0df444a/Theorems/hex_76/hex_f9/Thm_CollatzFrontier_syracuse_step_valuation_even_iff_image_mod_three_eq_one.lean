-- Prove2me | Theorems.hex_76.hex_f9.Thm_CollatzFrontier_syracuse_step_valuation_even_iff_image_mod_three_eq_one
-- name    : CollatzFrontier.syracuse_step_valuation_even_iff_image_mod_three_eq_one
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T00:59:30.035971+00:00
-- url     : https://prove2.me/theorems/76f9ae89-b417-5aff-bd9b-3462d5596977
-- title:
--   Even valuation iff the Syracuse image is 1 mod 3
-- statement:
--   The 2-adic valuation of 3n+1 is even precisely when the odd Syracuse image of n is congruent to 1 modulo 3; it is odd precisely when that image is 2 modulo 3. This follows by reducing 2^v·syracuseStep n = 3n+1 modulo 3, where 2 ≡ -1. It applies at every state of a Syracuse cycle, linking valuation parity to residues mod 3.
-- source:
--   Corollary of the mod-3 valuation parity theorem.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- For every n, `v₂(3n+1)` is even exactly when `syracuseStep n ≡ 1 (mod 3)`. -/
theorem syracuse_step_valuation_even_iff_image_mod_three_eq_one (n : ℕ) :
    Even ((3 * n + 1).factorization 2) ↔ syracuseStep n % 3 = 1 := by sorry
end CollatzFrontier
