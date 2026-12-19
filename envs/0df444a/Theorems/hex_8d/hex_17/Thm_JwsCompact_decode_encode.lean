-- Prove2me | Theorems.hex_8d.hex_17.Thm_JwsCompact_decode_encode
-- name    : JwsCompact.decode_encode
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T17:07:03.35188+00:00
-- url     : https://prove2.me/theorems/8d1788a1-c41e-50ac-b325-40e30faa609c
-- title:
--   Strict base64url decoding inverts encoding
-- statement:
--   For every list of bytes $bs$, `decode (encode bs) = some bs`: decoding the unpadded base64url encoding of $bs$ with the strict decoder always succeeds and returns exactly $bs$. The statement covers the empty list, lengths $\equiv 0,1,2 \pmod 3$, and every byte value. Source: RFC 4648 §5 and RFC 7515 §2.
-- source:
--   RFC 4648 section 5 (https://www.rfc-editor.org/rfc/rfc4648.html#section-5) and RFC 7515 section 2 (https://www.rfc-editor.org/rfc/rfc7515.html#section-2)

import Mathlib
import Definitions.hex_90.hex_8c.Def_JwsCompact

namespace JwsCompact

/-- Decoding the encoding of any octet string returns that string. -/
theorem decode_encode (bs : List Byte) :
    decode (encode bs) = some bs := by sorry

end JwsCompact
