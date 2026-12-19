-- Prove2me | Theorems.hex_b9.hex_61.Thm_JwsEd448Enc_decodeScalar_noncanonical
-- name    : JwsEd448Enc.decodeScalar_noncanonical
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:36:29.866427+00:00
-- url     : https://prove2.me/theorems/b961697e-9879-5ce0-b121-dc031102439e
-- title:
--   Ed448 scalar decoding rejects values at least L
-- statement:
--   For every integer $S$ with $L\le S<2^{456}$, decoding the 57-octet little-endian string of $S$ fails (returns nothing). In particular an encoding of $S+L$ is rejected for every $S$ with $S+L<2^{456}$. Source: RFC 8032 §5.2.7 step 1 (the integer must be in the range $0\le S<L$; otherwise the signature is invalid).
-- source:
--   RFC 8032 section 5.2.7 step 1

import Mathlib
import Definitions.hex_67.hex_aa.Def_JwsEd448Enc

namespace JwsEd448Enc

/-- The scalar half of a signature is rejected when its value is at least L. -/
theorem decodeScalar_noncanonical (S : ℕ) (h1 : L ≤ S) (h2 : S < 2 ^ 456) :
    decodeScalar (encodeScalar S) = none := by sorry

end JwsEd448Enc
