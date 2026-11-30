-- Prove2me | Theorems.hex_78.hex_89.Thm_AesGcmDebian_gcm_decrypt_ok
-- name    : AesGcmDebian.gcm_decrypt_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T21:13:36.706628+00:00
-- url     : https://prove2.me/theorems/7889ff5e-2ceb-551e-a1f9-c31acbf1556d
-- title:
--   CRYPTO_gcm128_decrypt decrypts the next piece of a message
-- statement:
--   `CRYPTO_gcm128_decrypt(ctx, in, out, len)` meets `gcmCryptSpec false false 144 gcmRep`: as for encryption (144-byte stack frame), writing the input XORed with the key stream at offset $|C|$ to `out` and representing the ciphertext extended by the input bytes. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call (bundle `AesGcmDebian_Spec`). The context representation is `gcmRep` (bundle `AesGcmDebian_GcmRep`).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_decrypt of the compiled object libcrypto-lib-gcm128.o

import Definitions.hex_4a.hex_3d.Def_AesGcmDebian_GcmRep

namespace AesGcmDebian

theorem gcm_decrypt_ok :
    publicOk "CRYPTO_gcm128_decrypt" (gcmCryptSpec false false 144 gcmRep) := by
  sorry

end AesGcmDebian
