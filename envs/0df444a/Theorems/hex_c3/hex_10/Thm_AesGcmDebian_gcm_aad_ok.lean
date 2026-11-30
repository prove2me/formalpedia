-- Prove2me | Theorems.hex_c3.hex_10.Thm_AesGcmDebian_gcm_aad_ok
-- name    : AesGcmDebian.gcm_aad_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T21:13:36.712132+00:00
-- url     : https://prove2.me/theorems/c310da9a-5f96-51df-9893-7718b6f32b81
-- title:
--   CRYPTO_gcm128_aad appends additional authenticated data
-- statement:
--   `CRYPTO_gcm128_aad(ctx, aad, len)` meets `gcmAadSpec gcmRep`: from a represented state with an IV, AAD $A$ and no ciphertext yet, and $len$ bytes $a$ with $|A| + |a| \le 2^{61}$ (64-byte stack frame), it returns $0$ with the context representing AAD $A \mathbin{+\!\!+} a$. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call (bundle `AesGcmDebian_Spec`). The context representation is `gcmRep` (bundle `AesGcmDebian_GcmRep`).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_aad of the compiled object libcrypto-lib-gcm128.o

import Definitions.hex_4a.hex_3d.Def_AesGcmDebian_GcmRep

namespace AesGcmDebian

theorem gcm_aad_ok :
    publicOk "CRYPTO_gcm128_aad" (gcmAadSpec gcmRep) := by
  sorry

end AesGcmDebian
