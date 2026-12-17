-- Prove2me | Theorems.hex_d9.hex_d1.Thm_HmacKeyNorm_normalize_length
-- name    : HmacKeyNorm.normalize_length
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T19:24:42.650489+00:00
-- url     : https://prove2.me/theorems/d9d1cbca-5175-598b-a789-edb260214f10
-- title:
--   HMAC key normalization yields exactly one block
-- statement:
--   **Key normalization produces exactly one block.** Let $H$ be a function on strings over a symbol type $\alpha$ whose output has exactly $L$ symbols on every input, let $B\ge L$ be the block width and $z\in\alpha$ a padding symbol. Then for every key $K$ (empty, shorter than, equal to, or longer than the block),
--
--   $$\bigl|\operatorname{normalize}(H,B,z,K)\bigr| = B .$$
--
--   If $|K|\le B$ the key is only padded; if $|K|>B$ it is replaced by its $L$-symbol hash and then padded, which is possible without overflow precisely because $L\le B$. The hypothesis $L\le B$ is used: with a digest wider than the block, a long key would normalize to more than $B$ symbols. This is the length claim implicit in RFC 2104 section 2 (the key is made into a $B$-byte string before XOR with the pads). It does not say anything about the contents of the block or about HMAC security.
-- source:
--   RFC 2104, https://www.rfc-editor.org/rfc/rfc2104.html#section-2, section 2 (keys longer than B are hashed first; step (1) appends zeros to make a B byte string)

import Mathlib
import Definitions.hex_cf.hex_50.Def_HmacKeyNorm

namespace HmacKeyNorm

/-- RFC 2104 section 2: if the hash output has exactly `L` symbols and `L ≤ B`, the normalized
key has exactly the block width `B`, for every key. -/
theorem normalize_length {α : Type} (H : List α → List α) (B L : Nat) (z : α)
    (hH : ∀ m, (H m).length = L) (hLB : L ≤ B) (K : List α) :
    (normalize H B z K).length = B := by sorry

end HmacKeyNorm
