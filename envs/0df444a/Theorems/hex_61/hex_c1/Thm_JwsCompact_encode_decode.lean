-- Prove2me | Theorems.hex_61.hex_c1.Thm_JwsCompact_encode_decode
-- name    : JwsCompact.encode_decode
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T17:09:09.956057+00:00
-- url     : https://prove2.me/theorems/61c16130-6480-504e-a893-c44ddc18d3c9
-- title:
--   Strict base64url decoding accepts only canonical encodings
-- statement:
--   For every string $s$ and byte list $bs$, if `decode s = some bs` then `encode bs = s`. Whatever the strict decoder accepts is already the canonical encoding of what it returns: there is exactly one accepted string for each octet string, with no padding character, no character outside the alphabet and no nonzero pad bits. Together with `decode_encode`, `encode` and the accepted strings are in bijection. Source: RFC 4648 §3.3, §3.5, §5; RFC 7515 §2, Appendix C.
-- source:
--   RFC 4648 sections 3.3, 3.5 and 5 (https://www.rfc-editor.org/rfc/rfc4648.html#section-3.5); RFC 7515 section 2 and Appendix C

import Mathlib
import Definitions.hex_90.hex_8c.Def_JwsCompact

namespace JwsCompact

/-- A string that the strict decoder accepts is exactly the encoding of the octets it returns: the encoding is canonical. -/
theorem encode_decode (s : List Char) (bs : List Byte) (h : decode s = some bs) :
    encode bs = s := by sorry

end JwsCompact
