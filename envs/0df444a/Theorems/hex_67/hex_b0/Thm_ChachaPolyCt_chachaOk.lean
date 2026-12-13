-- Prove2me | Theorems.hex_67.hex_b0.Thm_ChachaPolyCt_chachaOk
-- name    : ChachaPolyCt.chachaOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T15:34:45.749433+00:00
-- url     : https://prove2.me/theorems/67b0f83b-ab85-5389-b61a-dee943d4150d
-- title:
--   chacha.h, CRYPTO_chacha_20 — encrypts with ChaCha20 in constant time
-- statement:
--   For every deterministic kernel `k` (`KernelOk`), `ChachaOk (kernelProgram k)` (bundle `ChachaPolyCt_Leaf`): three leaf contracts (`PlainCall`), each with its argument registers and return address public (and a return site of the call: one of `returnSites`, with `sp` 16-byte aligned), inputs readable, the output writable, buffers away from the stack the call uses, and an AAPCS64 return with memory changed only in the output and that stack.
--   - `CRYPTO_chacha_20(out, in, n, key, nonce, ctr)`, in place or on disjoint buffers, the counter in `w5`: when neither the 32-byte key nor the 12-byte nonce overlaps the output, the output is RFC 8439's `chacha20_encrypt` of the input under the key, the counter and the nonce, all read at entry (the 32-bit block counter wraps).
--   - `ChaCha20_ctr32_nohw(out, in, n, key, block)` with `n > 0`, and `ChaCha20_ctr32_neon` with `n ≥ 192` (what `CRYPTO_chacha_20` passes it), the 16-byte block holding the counter then the nonce, the counter not wrapping: the same output.
--
--   Key, nonce and input may be secret; afterwards the output, the stack used, the caller-saved registers and the flags may hold secrets.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/chacha.cc (CRYPTO_chacha_20) and crypto/chacha/asm/chacha-armv8.pl

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

open ChachaPolyCt

theorem ChachaPolyCt.chachaOk :
    ∀ k, KernelOk k → ChachaOk (kernelProgram k) := by
  sorry
