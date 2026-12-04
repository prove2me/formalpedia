-- Prove2me | Theorems.hex_8d.hex_f4.Thm_ChachaPolyBoringssl_internalOkAll_ChaCha20_ctr32_neon_v2
-- name    : ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_neon_v2
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-04T15:19:19.712914+00:00
-- url     : https://prove2.me/theorems/8df40912-428e-5368-967c-96424a3cfa67
-- title:
--   chacha-armv8.pl, ChaCha20_ctr32_neon — XORs the ChaCha20 key stream into the input
-- statement:
--   Total correctness of the assembly function `ChaCha20_ctr32_neon(out, in, in_len, key, counter)` (`x0`–`x4`), not exported, under `internalOkAll` with `ctr32Spec` (stack frame 288 bytes, minimum length 1; bundle `ChachaPolyBoringssl_AeadSpecV2`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, it returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched. Ghost: the buffers, the 32-byte key, the counter $c$, the 12-byte nonce.
--   - **Before:** `in_len` $= n \ge 1$ input bytes $x$ at `in` and $n$ output bytes at `out`, in place or in separate buffers (the input owned or read-only); the key at `key`, owned or read-only on its own or anywhere inside the input or the output (`ChachaG.keyRegions`: `CRYPTO_chacha_20` passes a caller's key pointer through when it is aligned), read as on entry; the 16 bytes $c$ (little-endian) followed by the nonce at `counter`, owned or read-only; $c + \lceil n/64 \rceil \le 2^{32}$.
--   - **After:** at `out`, `chacha20Encrypt key c nonce x`; the key (when on its own) and the counter block handed back.
--
--   **Formalization note.** The only caller, `CRYPTO_chacha_20`, takes this routine when `ChaCha20_ctr32_neon_capable` holds, “`len >= 192`”. The contract admits every nonzero length, which the code also handles (its short inputs run through the code shared with `ChaCha20_ctr32_nohw`); the contract was executed on the semantics at lengths from 1 up, including below 192. The statement is the stronger one: what the code does, not only what its caller needs.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/asm/chacha-armv8.pl (ChaCha20_ctr32_neon)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_neon_v2 :
    internalOkAll "ChaCha20_ctr32_neon" (fun _ _ => ctr32Spec (fr "ChaCha20_ctr32_neon") 1) := by
  sorry
