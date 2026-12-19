-- Prove2me | Theorems.hex_6c.hex_be.Thm_JwsEd448Enc_parity_of_negation
-- name    : JwsEd448Enc.parity_of_negation
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:35:40.480644+00:00
-- url     : https://prove2.me/theorems/6cbe219a-c1d1-5b4f-8f17-79a2552cb2e2
-- title:
--   Ed448: x and p - x have different parity
-- statement:
--   For every integer $x$ with $0<x<p$ ($p=2^{448}-2^{224}-1$), $(p-x)\bmod 2\neq x\bmod 2$: the two square roots $x$ and $p-x$ of the same value have opposite parity, because $p$ is odd. Source: RFC 8032 §5.2.3 step 4 (select the root whose parity is $x_0$).
-- source:
--   RFC 8032 section 5.2.3 step 4

import Mathlib
import Definitions.hex_67.hex_aa.Def_JwsEd448Enc

namespace JwsEd448Enc

/-- For 0 < x < p the elements x and p - x have different parity, so the sign bit selects the square root. -/
theorem parity_of_negation (x : ℕ) (h0 : 0 < x) (h1 : x < p) :
    (p - x) % 2 ≠ x % 2 := by sorry

end JwsEd448Enc
