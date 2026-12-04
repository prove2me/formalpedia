-- Prove2me | Theorems.hex_ce.hex_24.Thm_ChachaPolyBoringssl_internalOkAll_ChaCha20_ctr32_nohw
-- name    : ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_nohw
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T01:23:15.467581+00:00
-- url     : https://prove2.me/theorems/ce24c58c-774c-5411-b546-0a81df05d5d4
-- title:
--   chacha-armv8.pl, ChaCha20_ctr32_nohw — XORs the ChaCha20 key stream into the input
-- statement:
--   Total correctness of the assembly function `ChaCha20_ctr32_nohw(out, in, in_len, key, counter)` (`x0`–`x4`), not exported, under `internalOkAll` with `ctr32Spec` (stack frame 160 bytes, minimum length 1; bundle `ChachaPolyBoringssl_AeadSpec`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, it returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched. Ghost: the buffers, the 32-byte key, the counter $c$, the 12-byte nonce.
--   - **Before:** `in_len` $= n \ge 1$ input bytes $x$ at `in` and $n$ output bytes at `out`, in place or in separate buffers (the input owned or read-only); the key at `key` and the 16 bytes $c$ (little-endian) followed by the nonce at `counter`, each owned or read-only; $c + \lceil n/64 \rceil \le 2^{32}$ (the counter does not overflow).
--   - **After:** at `out`, `chacha20Encrypt key c nonce x`; the key and the counter block handed back.
--
--   The two conditions are the header's: “`in_len` may not be zero”, and “If the counter overflows, the output is undefined.”
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/asm/chacha-armv8.pl (ChaCha20_ctr32_nohw)

import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec

open ChachaPolyBoringssl

theorem ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_nohw :
    internalOkAll "ChaCha20_ctr32_nohw" (fun _ _ => ctr32Spec (fr "ChaCha20_ctr32_nohw") 1) := by
  sorry
