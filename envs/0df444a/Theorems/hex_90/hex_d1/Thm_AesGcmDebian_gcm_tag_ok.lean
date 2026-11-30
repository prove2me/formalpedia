-- Prove2me | Theorems.hex_90.hex_d1.Thm_AesGcmDebian_gcm_tag_ok
-- name    : AesGcmDebian.gcm_tag_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T21:13:40.666265+00:00
-- url     : https://prove2.me/theorems/90d1f83e-fcfc-5a81-a27a-a4968994aa4b
-- title:
--   CRYPTO_gcm128_tag writes the tag and returns to the keyed state
-- statement:
--   `CRYPTO_gcm128_tag(ctx, tag, len)` meets `gcmTagSpec gcmRep`: from a represented state with an IV (4224-byte stack frame) it writes the first $\min(len, 16)$ bytes of the tag block of the message to `tag` and leaves the context representing the keyed state. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call (bundle `AesGcmDebian_Spec`). The context representation is `gcmRep` (bundle `AesGcmDebian_GcmRep`).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_tag of the compiled object libcrypto-lib-gcm128.o

import Definitions.hex_4a.hex_3d.Def_AesGcmDebian_GcmRep

namespace AesGcmDebian

theorem gcm_tag_ok :
    publicOk "CRYPTO_gcm128_tag" (gcmTagSpec gcmRep) := by
  sorry

end AesGcmDebian
