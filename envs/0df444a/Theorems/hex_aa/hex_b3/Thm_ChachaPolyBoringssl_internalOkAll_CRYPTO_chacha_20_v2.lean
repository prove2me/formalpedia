-- Prove2me | Theorems.hex_aa.hex_b3.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_chacha_20_v2
-- name    : ChachaPolyBoringssl.internalOkAll_CRYPTO_chacha_20_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:21:29.984146+00:00
-- url     : https://prove2.me/theorems/aab376e9-8327-5266-82a2-348eb5cd4b9b
-- title:
--   chacha.h, CRYPTO_chacha_20 — RFC 8439 ChaCha20 encryption from any 32-bit block counter, wrapping
-- statement:
--   Total correctness of `CRYPTO_chacha_20(out, in, in_len, key, nonce, counter)` (`x0`–`x4`, `w5`) under `internalOkAll` with `chacha20Spec` and a stack frame of 400 bytes (bundle `ChachaPolyBoringssl_AeadSpecV2`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, it returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched. Ghost: the buffers, the 32-byte key, the counter $c$ (`w5`), the 12-byte nonce.
--   - **Before:** `in_len` $= n$ input bytes $x$ at `in` (any $n$, zero included) and $n$ output bytes at `out`, in place or in separate buffers (the input owned or read-only); the nonce at `nonce`, owned or read-only on its own, or anywhere inside the input or the output (read as on entry); the key at `key`, owned or read-only on its own, or inside the input when that is a separate buffer, or, when the counter does not wrap ($c + \lceil n/64 \rceil \le 2^{32}$), anywhere inside the input or the output (`ChachaG.keyRegions`). `chacha.h` constrains only `in` and `out`; with the key inside memory the call writes and a wrapping counter the code computes something else (it calls the assembly a second time, which reads the key after the first call overwrote it), so the contract leaves that case out.
--   - **After:** at `out`, `chacha20Encrypt key c nonce x`, RFC 8439's ChaCha20 with the block counter taken modulo $2^{32}$ (it wraps, as the header says); the key and nonce handed back when they were on their own (as on entry).
--
--   The function is declared in the public header `include/openssl/chacha.h`; the static link of the mission's API keeps it without exporting it, so the judgment is `internalOkAll`. Its contract states the header's whole documented behaviour: every length and every counter, the wrap included.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/chacha.h and crypto/chacha/chacha.cc (CRYPTO_chacha_20)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.internalOkAll_CRYPTO_chacha_20_v2 :
    internalOkAll "CRYPTO_chacha_20" (fun _ _ => chacha20Spec (fr "CRYPTO_chacha_20")) := by
  sorry
