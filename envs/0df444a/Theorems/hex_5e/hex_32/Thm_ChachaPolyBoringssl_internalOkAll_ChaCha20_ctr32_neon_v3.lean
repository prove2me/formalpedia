-- Prove2me | Theorems.hex_5e.hex_32.Thm_ChachaPolyBoringssl_internalOkAll_ChaCha20_ctr32_neon_v3
-- name    : ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_neon_v3
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T18:18:01.811698+00:00
-- url     : https://prove2.me/theorems/5e325ca4-3fe4-5210-a36b-307e9dbe536e
-- title:
--   chacha-armv8.pl, ChaCha20_ctr32_neon — XORs the ChaCha20 key stream into the input
-- statement:
--   Total correctness of the assembly function `ChaCha20_ctr32_neon(out, in, in_len, key, counter)` (`x0`–`x4`), not exported, under `internalOkAll` with `ctr32LentSpec` (stack frame 288 bytes, minimum length 1; bundle `ChachaPolyBoringssl_Ctr32Lent`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, it returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched. Ghost: the buffers, the 32-byte key, the counter $c$, the 12-byte nonce, and a lent region.
--   - **Before:** `in_len` $= n \ge 1$ input bytes $x$ at `in` and $n$ output bytes at `out`, in place or in separate buffers (the input owned or read-only); a lent region: bytes at some address, owned or read-only, that the call does not otherwise use; the key at `key`, owned or read-only on its own, or anywhere inside the input, the output or the lent region (`ChachaLentG.keyRegions`), read as on entry (`CRYPTO_chacha_20` passes a caller's key pointer through when it is aligned, and on a counter wrap it calls this function once per chunk, so the key may extend past the chunk into memory the caller lends); the 16 bytes $c$ (little-endian) followed by the nonce at `counter`, owned or read-only; $c + \lceil n/64 \rceil \le 2^{32}$.
--   - **After:** at `out`, `chacha20Encrypt key c nonce x`; the key (when on its own), the lent region and the counter block handed back unchanged. With an empty lent region the contract is `ctr32Spec` of bundle `ChachaPolyBoringssl_AeadSpecV2`.
--
--   **Formalization note.** The only caller, `CRYPTO_chacha_20`, takes this routine when `ChaCha20_ctr32_neon_capable` holds, “`len >= 192`”. The contract admits every nonzero length, which the code also handles (its short inputs run through the code shared with `ChaCha20_ctr32_nohw`); the contract was executed on the semantics at lengths from 1 up, including below 192. The statement is the stronger one: what the code does, not only what its caller needs.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/asm/chacha-armv8.pl (ChaCha20_ctr32_neon)

import Definitions.hex_05.hex_06.Def_ChachaPolyBoringssl_Ctr32Lent

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_neon_v3 :
    internalOkAll "ChaCha20_ctr32_neon" (fun _ _ => ctr32LentSpec (fr "ChaCha20_ctr32_neon") 1) := by
  sorry
