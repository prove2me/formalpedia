-- Prove2me | Theorems.hex_d2.hex_5a.Thm_JwsEd25519Enc_encodePoint_length
-- name    : JwsEd25519Enc.encodePoint_length
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:06:53.180353+00:00
-- url     : https://prove2.me/theorems/d25a043f-0924-5d2a-ae44-9ce4a13787c4
-- title:
--   Ed25519 point encoding length
-- statement:
--   Ed25519 public keys and the point R of a signature are 32 octets: for all natural numbers $x,y$, `encodePoint x y` has length $32$ (no hypothesis on $x,y$ is needed since the coding keeps $y + 2^{255}(x \bmod 2)$ modulo $2^{256}$). Source: RFC 8032 §5.1.2 and Table 1 ($b=256$).
-- source:
--   RFC 8032 section 5.1.2 (https://www.rfc-editor.org/rfc/rfc8032.html#section-5.1.2)

import Mathlib
import Definitions.hex_89.hex_20.Def_JwsEd25519Enc

namespace JwsEd25519Enc

/-- An Ed25519 point encoding has 32 octets. -/
theorem encodePoint_length (x y : ℕ) :
    (encodePoint x y).length = 32 := by sorry

end JwsEd25519Enc
