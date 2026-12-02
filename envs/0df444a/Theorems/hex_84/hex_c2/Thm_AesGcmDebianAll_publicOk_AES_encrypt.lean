-- Prove2me | Theorems.hex_84.hex_c2.Thm_AesGcmDebianAll_publicOk_AES_encrypt
-- name    : AesGcmDebianAll.publicOk_AES_encrypt
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:19:03.869545+00:00
-- url     : https://prove2.me/theorems/84c24901-5d6b-5323-a1e5-bad35e333141
-- title:
--   FIPS 197 §5.1 — AES_encrypt, the T-table C code, computes Cipher() on one block
-- statement:
--   Total correctness of the exported function `AES_encrypt(in, out, key)` (`x0`, `x1`, `x2`) in Debian's AArch64 object code of OpenSSL's `aes_core.c`, under the contract `encryptCSpec`, `publicOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU, every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. Ghost $(io, roK, key, ks, p, o)$.
--   - **Before:** `KeySchedOkC key ks` (the key schedule in the C code's word layout), with $ks$ at `key` (owned or read-only); the 16-byte block $p$ at `in` and 16 bytes $o$ at `out`, either in place (`in = out`) or in separate buffers with $p$ owned or read-only; an 80-byte stack frame.
--   - **After:** `Fips197.encrypt key p`, the AES encryption of $p$ under `key`, at `out` (at `in` in place); $p$ in a separate buffer and $ks$ handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/aes/aes_core.c lines 3173–3300 (AES_encrypt)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_AES_encrypt :
    publicOk "AES_encrypt" (fun _ _ => encryptCSpec) := by
  sorry

end AesGcmDebianAll
