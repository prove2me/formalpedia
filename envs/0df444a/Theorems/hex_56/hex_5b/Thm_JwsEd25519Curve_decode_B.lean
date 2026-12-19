-- Prove2me | Theorems.hex_56.hex_5b.Thm_JwsEd25519Curve_decode_B
-- name    : JwsEd25519Curve.decode_B
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:24:36.108469+00:00
-- url     : https://prove2.me/theorems/565bb5a1-9e34-5ef1-9c98-bfcaf50dbfd1
-- title:
--   Ed25519: the base point decodes from its encoding
-- statement:
--   Non-vacuity of `decode_encode`: the base point $B$ of Table 1 (on the curve by `B_onCurve`) is returned by decoding its own encoding.
-- source:
--   RFC 8032 section 5.1.3 (https://www.rfc-editor.org/rfc/rfc8032.html#section-5.1.3) and Table 1

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- The base point decodes from its own encoding. -/
theorem decode_B :
    decodePoint (encode B) = some B := by sorry

end JwsEd25519Curve
