-- Prove2me | Theorems.hex_7f.hex_31.Thm_ChachaPolyBoringssl_internalOk_chacha20_poly1305_seal_v2
-- name    : ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:07:19.527135+00:00
-- url     : https://prove2.me/theorems/7f31ec99-d962-5f8e-964c-999d0e79d463
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_seal — encrypts and writes the RFC 8439 tag, the extra ciphertext included
-- statement:
--   Total correctness of the assembly function `chacha20_poly1305_seal(out, in, len, ad, ad_len, data)` (`x0`–`x5`), not exported, under `internalOk` with `kernelSealSpec` and a stack frame of 80 bytes (bundle `ChachaPolyBoringssl_AeadSpecV2`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition with every byte it owns or reads below $2^{48}$, it returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched. Ghost: the buffers, where the AD lies (`adAt`), the 32-byte key, the 12-byte nonce, the AD and the extra ciphertext $ex$ at address $e$.
--   - **Before:** `len` $= n$ plaintext bytes $x$ at `in` and an output region of at least $n$ bytes at `out`, either in place (`in = out`, the input the region's first $n$ bytes) or in separate buffers (the input owned or read-only); `ad_len` bytes of AD at `ad`, owned or read-only on their own, or inside the output region (`inside`: the entry memory holds them there, `ReadInside`); the 64 bytes at `data`: the key, the counter 0 (4 zero bytes), the nonce, then $e$ and $|ex|$ as 8-byte little-endian words, with the bytes $ex$ at $e$; $n + |ex| < 2^{38} - 64$.
--   - **After:** in the first $n$ bytes at `out`, $ct$ = `chacha20Encrypt key 1 nonce x` (RFC 8439's encryption from block counter 1), the rest of the output region kept; in the first 16 bytes of `data`, `aeadTag key nonce ad (ct ++ ex)`, RFC 8439's tag over the AD as it was on entry and the ciphertext followed by $ex$ (the other 48 bytes unspecified); $ex$, and the AD when it lies on its own, handed back.
--
--   The kernel encrypts only `in`; its callers pass in $ex$ the ciphertext of `EVP_AEAD_CTX_seal_scatter`'s `extra_in`, which they encrypt beforehand.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl (chacha20_poly1305_seal)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal_v2 :
    internalOk "chacha20_poly1305_seal" (fun _ _ => kernelSealSpec (fr "chacha20_poly1305_seal")) := by
  sorry
