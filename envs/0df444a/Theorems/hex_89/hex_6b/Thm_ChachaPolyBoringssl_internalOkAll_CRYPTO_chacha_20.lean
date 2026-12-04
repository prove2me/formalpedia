-- Prove2me | Theorems.hex_89.hex_6b.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_chacha_20
-- name    : ChachaPolyBoringssl.internalOkAll_CRYPTO_chacha_20
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-04T01:34:17.107599+00:00
-- url     : https://prove2.me/theorems/896b67a2-7b3a-54bc-9ed1-35a26fa0d168
-- title:
--   chacha.h, CRYPTO_chacha_20 — RFC 8439 ChaCha20 encryption from any 32-bit block counter, wrapping
-- statement:
--   Total correctness of `CRYPTO_chacha_20(out, in, in_len, key, nonce, counter)` (`x0`–`x4`, `w5`) under `internalOkAll` with `chacha20Spec` and a stack frame of 400 bytes (bundle `ChachaPolyBoringssl_AeadSpec`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, it returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched. Ghost: the buffers, the 32-byte key, the counter $c$ (`w5`), the 12-byte nonce.
--   - **Before:** `in_len` $= n$ input bytes $x$ at `in` (any $n$, zero included) and $n$ output bytes at `out`, in place or in separate buffers (the input owned or read-only); the key at `key` and the nonce at `nonce`, each owned or read-only.
--   - **After:** at `out`, `chacha20Encrypt key c nonce x`, RFC 8439's ChaCha20 with the block counter taken modulo $2^{32}$ (it wraps, as the header says); the key and nonce handed back.
--
--   The function is declared in the public header `include/openssl/chacha.h`; the static link of the mission's API keeps it without exporting it, so the judgment is `internalOkAll`. Its contract states the header's whole documented behaviour: every length and every counter, the wrap included.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/chacha.h and crypto/chacha/chacha.cc (CRYPTO_chacha_20)

import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec

open ChachaPolyBoringssl

theorem ChachaPolyBoringssl.internalOkAll_CRYPTO_chacha_20 :
    internalOkAll "CRYPTO_chacha_20" (fun _ _ => chacha20Spec (fr "CRYPTO_chacha_20")) := by
  sorry
