-- Prove2me | Theorems.hex_ba.hex_07.Thm_AesGcmDebianAll_gcm_setiv_ok
-- name    : AesGcmDebianAll.gcm_setiv_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:06:56.814157+00:00
-- url     : https://prove2.me/theorems/ba07bda1-f172-5eba-91da-b41f5a18d496
-- title:
--   CRYPTO_gcm128_setiv starts a message with the given IV, for every configuration
-- statement:
--   `CRYPTO_gcm128_setiv(ctx, iv, len)` meets `gcmSetivSpec 160 gcmRepAll`: from any represented state of a configuration the CPU runs, the key schedule of its key and $len$ IV bytes with $8\,len < 2^{64}$ (160-byte stack frame), it returns with the context representing the same key, the IV, empty AAD and no ciphertext. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmAllLib`, and for every CPU, every placement and hook table with `EnvOk`, the placed function meets the contract on the semantics with CPU features (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's read-only data lent to the call (bundle `AesGcmDebianAll_Spec`). The context representation is `gcmRepAll` (bundle `AesGcmDebianAll_GcmRep`), over every configuration `cfg` (AES implementation and GHASH implementation).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_setiv of the compiled object libcrypto-lib-gcm128.o (Debian OpenSSL 3.5.9, arm64)

import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep

namespace AesGcmDebianAll

theorem gcm_setiv_ok :
    publicOk "CRYPTO_gcm128_setiv" (gcmSetivSpec 160 gcmRepAll) := by
  sorry

end AesGcmDebianAll
