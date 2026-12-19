-- Prove2me | Theorems.hex_90.hex_7a.Thm_JwsCompact_encode_chars
-- name    : JwsCompact.encode_chars
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T17:13:38.258482+00:00
-- url     : https://prove2.me/theorems/907ab575-301e-56a9-bb81-0ba0fb2a0ba2
-- title:
--   A base64url encoding uses only alphabet characters and never a period or padding
-- statement:
--   For every list of bytes $bs$, every character $c$ of `encode bs` is an entry of the alphabet `A–Z a–z 0–9 - _`, is not the period `.`, and is not the padding character `=`. In particular an encoding never contains the separator of the compact serialization. Source: RFC 4648 §5 (Table 2), RFC 7515 §2 and §7.1.
-- source:
--   RFC 4648 section 5, Table 2 (https://www.rfc-editor.org/rfc/rfc4648.html#section-5); RFC 7515 section 2 (trailing = omitted) and section 7.1 (period separators)

import Mathlib
import Definitions.hex_90.hex_8c.Def_JwsCompact

namespace JwsCompact

/-- Every character of an encoding is in the alphabet, and is neither the period nor the padding character. -/
theorem encode_chars (bs : List Byte) :
    ∀ c ∈ encode bs, c ∈ alphabet ∧ c ≠ '.' ∧ c ≠ '=' := by sorry

end JwsCompact
