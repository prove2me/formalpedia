-- Prove2me | Theorems.hex_a1.hex_f9.Thm_AesGcmDebian_gcm_finish_ok
-- name    : AesGcmDebian.gcm_finish_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T21:13:38.163267+00:00
-- url     : https://prove2.me/theorems/a1f9aec3-e2b1-585c-ae52-00619be92278
-- title:
--   CRYPTO_gcm128_finish checks the tag and returns to the keyed state
-- statement:
--   `CRYPTO_gcm128_finish(ctx, tag, len)` meets `gcmFinishSpec gcmRep` and `gcmFinishBadSpec gcmRep`: with a nonzero `tag` and $len \le 16$ (4176-byte stack frame) it returns $0$ exactly when the $len$ bytes are the leading bytes of the tag block of the represented message; with a null `tag` or $len > 16$ it returns $-1$; in both cases the context then represents the keyed state. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call (bundle `AesGcmDebian_Spec`). The context representation is `gcmRep` (bundle `AesGcmDebian_GcmRep`).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_finish of the compiled object libcrypto-lib-gcm128.o

import Definitions.hex_4a.hex_3d.Def_AesGcmDebian_GcmRep

namespace AesGcmDebian

theorem gcm_finish_ok :
    publicOk "CRYPTO_gcm128_finish" (gcmFinishSpec gcmRep) ∧
    publicOk "CRYPTO_gcm128_finish" (gcmFinishBadSpec gcmRep) := by
  sorry

end AesGcmDebian
