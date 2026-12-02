-- Prove2me | Theorems.hex_65.hex_54.Thm_AesGcmDebianAll_internalOk_gcm_init_4bit
-- name    : AesGcmDebianAll.internalOk_gcm_init_4bit
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:20:39.344194+00:00
-- url     : https://prove2.me/theorems/655449b6-bd23-5dec-a288-11905c47213e
-- title:
--   gcm128.c, gcm_init_4bit — writes the 16-entry table of multiples of the hash subkey
-- statement:
--   Total correctness of the `static` function `gcm_init_4bit(Htable, H)` (`x0`, `x1`; symbol `gcm_init_4bit [libcrypto_lib_gcm128]`) in Debian's AArch64 object code of OpenSSL's `gcm128.c`, under the contract `init4Spec 32`, `internalOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU, every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. Ghost $(ro, H, ht)$.
--   - **Before:** 256 owned bytes $ht$ at `Htable`; `hNative H` (the hash subkey $H$ as two native 64-bit words, the high half first) at `H` (owned or read-only); a 32-byte stack frame.
--   - **After:** `htable4 H` at `Htable`: for $i = 0, \dots, 15$ the block $P_i \bullet H$, where $P_i$ is the block whose first four bits are the bits of $i$ (most significant first) and the rest zero, as two native 64-bit words, the high half first; $H$ handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/gcm128.c lines 88–160 (gcm_init_4bit)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem internalOk_gcm_init_4bit :
    internalOk "gcm_init_4bit [libcrypto_lib_gcm128]" (fun _ _ => init4Spec 32) := by
  sorry

end AesGcmDebianAll
