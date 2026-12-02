-- Prove2me | Theorems.hex_ac.hex_95.Thm_AesGcmDebianAll_internalOk_gcm_gmult_4bit
-- name    : AesGcmDebianAll.internalOk_gcm_gmult_4bit
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:21:11.146152+00:00
-- url     : https://prove2.me/theorems/ac95d96c-1fe2-5d02-9c12-ffc1c5d9cadb
-- title:
--   gcm128.c, gcm_gmult_4bit — multiplies the GHASH accumulator by the hash subkey with the 4-bit table
-- statement:
--   Total correctness of the `static` function `gcm_gmult_4bit(Xi, Htable)` (`x0`, `x1`; symbol `gcm_gmult_4bit [libcrypto_lib_gcm128]`) in Debian's AArch64 object code of OpenSSL's `gcm128.c`, under the contract `gmult4Spec`, `internalOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU, every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. Ghost $(ro, H, xi)$.
--   - **Before:** the 16-byte block $xi$ owned at `Xi`; `htable4 H` at `Htable` (owned or read-only). No stack.
--   - **After:** the block $xi \bullet H$ (SP 800-38D §6.3) at `Xi`; the table handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/gcm128.c lines 168–244 (gcm_gmult_4bit)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem internalOk_gcm_gmult_4bit :
    internalOk "gcm_gmult_4bit [libcrypto_lib_gcm128]" (fun _ _ => gmult4Spec) := by
  sorry

end AesGcmDebianAll
