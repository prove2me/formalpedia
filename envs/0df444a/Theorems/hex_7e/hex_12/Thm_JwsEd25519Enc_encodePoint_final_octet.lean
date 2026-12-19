-- Prove2me | Theorems.hex_7e.hex_12.Thm_JwsEd25519Enc_encodePoint_final_octet
-- name    : JwsEd25519Enc.encodePoint_final_octet
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:07:44.426506+00:00
-- url     : https://prove2.me/theorems/7e1203a1-462f-500f-a4d7-bb56f9599cc5
-- title:
--   Ed25519 point encoding: final octet and low 31 octets
-- statement:
--   For all $x,y$ with $y<p$: the final (32nd) octet of `encodePoint x y` is $\lfloor y/2^{248}\rfloor + 128\,(x \bmod 2)$, and $\lfloor y/2^{248}\rfloor<128$; so the most significant bit of the final octet is exactly $x\bmod 2$ and its seven low bits are the top bits of $y$. The little-endian integer formed by the first 31 octets is $y \bmod 2^{248}$. Unlike Ed448, the final octet of $y$ alone is not zero; only its top bit is. Source: RFC 8032 §5.1.2 ("The most significant bit of the final octet is always zero" before the sign bit is copied there).
-- source:
--   RFC 8032 section 5.1.2

import Mathlib
import Definitions.hex_89.hex_20.Def_JwsEd25519Enc

namespace JwsEd25519Enc

/-- The final octet of an Ed25519 point encoding is y / 2^248 + 128 (x mod 2), with y / 2^248 below 128, and the first 31 octets hold y mod 2^248. -/
theorem encodePoint_final_octet (x y : ℕ) (hy : y < p) :
    (encodePoint x y).getLast? = some (byteOf (y / 2 ^ 248 + 128 * (x % 2))) ∧
    y / 2 ^ 248 < 128 ∧ leValue ((encodePoint x y).take 31) = y % 2 ^ 248 := by sorry

end JwsEd25519Enc
