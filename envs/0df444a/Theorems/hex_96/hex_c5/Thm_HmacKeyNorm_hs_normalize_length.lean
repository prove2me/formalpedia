-- Prove2me | Theorems.hex_96.hex_c5.Thm_HmacKeyNorm_hs_normalize_length
-- name    : HmacKeyNorm.hs_normalize_length
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T19:28:09.554495+00:00
-- url     : https://prove2.me/theorems/96c5aff4-bb2d-5de1-b2ca-df634e27cfff
-- title:
--   HMAC key normalization at the HS256, HS384 and HS512 widths
-- statement:
--   **Key normalization at the three JWS HMAC widths.** JWS HS256, HS384 and HS512 use HMAC with SHA-256, SHA-384 and SHA-512 (RFC 7518 section 3.2). Those hashes have digest widths $32$, $48$ and $64$ bytes and block widths $64$, $128$ and $128$ bytes (RFC 6234; RFC 4231 section 4.7 for the 128-byte block of SHA-384 and SHA-512). For an arbitrary hash function $H$ on byte strings and an arbitrary byte-string key $K$, the statement is the conjunction of three implications:
--
--   - if $H$ always outputs $32$ bytes, then $\operatorname{normalize}(H,64,0,K)$ has exactly $64$ bytes;
--   - if $H$ always outputs $48$ bytes, then $\operatorname{normalize}(H,128,0,K)$ has exactly $128$ bytes;
--   - if $H$ always outputs $64$ bytes, then $\operatorname{normalize}(H,128,0,K)$ has exactly $128$ bytes.
--
--   The three antecedents are mutually exclusive for any single $H$, so for a given $H$ at most one implication is non-vacuous. These widths are not the JWS minimum key lengths ($32$, $48$, $64$ bytes), which are a separate requirement of RFC 7518. The statement is about lengths only: it says nothing about SHA-2, about HMAC security, or about deployed software.
-- source:
--   RFC 2104 section 2 (https://www.rfc-editor.org/rfc/rfc2104.html#section-2); RFC 7518 section 3.2 (https://www.rfc-editor.org/rfc/rfc7518.html#section-3.2) for HS256/384/512; RFC 4231 section 4.7 (https://www.rfc-editor.org/rfc/rfc4231.html#section-4.7) for the 128-byte block; RFC 6234 for digest and block sizes

import Mathlib
import Definitions.hex_cf.hex_50.Def_HmacKeyNorm

namespace HmacKeyNorm

/-- RFC 2104 section 2 at the three JWS HMAC widths (RFC 7518 section 3.2, hashes SHA-256,
SHA-384, SHA-512 with block widths 64, 128, 128 bytes and digest widths 32, 48, 64 bytes):
for any hash function with the stated digest width, normalizing any octet-string key yields
exactly one block. -/
theorem hs_normalize_length (H : List UInt8 → List UInt8) (K : List UInt8) :
    ((∀ m, (H m).length = 32) → (normalize H 64 0 K).length = 64) ∧
    ((∀ m, (H m).length = 48) → (normalize H 128 0 K).length = 128) ∧
    ((∀ m, (H m).length = 64) → (normalize H 128 0 K).length = 128) := by sorry

end HmacKeyNorm
