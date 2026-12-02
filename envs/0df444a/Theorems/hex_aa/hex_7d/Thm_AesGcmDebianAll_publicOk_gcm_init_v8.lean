-- Prove2me | Theorems.hex_aa.hex_7d.Thm_AesGcmDebianAll_publicOk_gcm_init_v8
-- name    : AesGcmDebianAll.publicOk_gcm_init_v8
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:09:43.193592+00:00
-- url     : https://prove2.me/theorems/aa7d3e31-902b-5db9-a1c1-198299454537
-- title:
--   ghashv8-armx.pl, gcm_init_v8 — writes the twisted powers H, …, H⁸ of the hash key and their Karatsuba halves
-- statement:
--   Total correctness of the exported function `gcm_init_v8(Htable, H)` (`x0`, `x1`) in Debian's AArch64 object code of OpenSSL's `ghashv8-armx.pl`, under the contract `initV8Spec`, `publicOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU reporting FP, Advanced SIMD and PMULL (`ReqPmull`), every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. On a CPU without these features the statement asserts nothing. Ghost $(ro, H, ht)$, $H$ a 128-bit block.
--   - **Before:** 192 owned bytes $ht$ at `Htable`; at `H` the 16 bytes `hNative H` (owned or read-only): the two halves of $H$ as native little-endian 64-bit words, high half first, as `CRYPTO_gcm128_init` stores them. No stack.
--   - **After:** `htable H` at `Htable`: for $j = 0, 1, 2, 3$, with $a$ = `twist` $H^{2j+1}$ and $b$ = `twist` $H^{2j+2}$ (powers for SP 800-38D's `•`), the 16 little-endian bytes of $a$, the 8 of `kara a` (the XOR of its halves), the 8 of `kara b`, and the 16 of $b$. `hNative H` handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/asm/ghashv8-armx.pl lines 96–103 (gcm_init_v8)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_gcm_init_v8 :
    publicOk "gcm_init_v8" (onCpu ReqPmull AesGcmDebian.initV8Spec) := by
  sorry

end AesGcmDebianAll
