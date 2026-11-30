-- Prove2me | Theorems.hex_bf.hex_1e.Thm_AesGcmDebian_internalOk_armv8_aes_gcm_initkey_nonNull_of_set_encrypt_key_gcm128_init
-- name    : AesGcmDebian.internalOk_armv8_aes_gcm_initkey_nonNull_of_set_encrypt_key_gcm128_init
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T22:36:28.238491+00:00
-- url     : https://prove2.me/theorems/bf1e10fa-ae47-53a0-9beb-e1b5af8c4d2e
-- title:
--   If aes_v8_set_encrypt_key and CRYPTO_gcm128_init meet their contracts, armv8_aes_gcm_initkey with non-null pointers keys the engine
-- statement:
--   For every representation `Rep`: if `aes_v8_set_encrypt_key` meets `setKeySpec` (for every placement) and `CRYPTO_gcm128_init` meets `gcmInitSpec Rep`, then the local `armv8_aes_gcm_initkey(ctx, key, keylen)` meets `provInitkeyNonNullSpec (provRepOf Rep)` (bundle `AesGcmDebian_InitkeyNonNull`): with `key` and `ctx + 704` nonzero, $keylen \in \{16, 24, 32\}$, a capability word with `CapOk` and a 4176-byte stack frame, it returns $1$ with `key_set` set and the engine representing the keyed state of the key. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call; `internalOk` is the same for a local (non-exported) symbol (bundle `AesGcmDebian_Spec`). `provRepOf Rep` represents the provider's engine bytes by the `GCM128_CONTEXT` representation `Rep` at offset 248, the AES key schedule of the key at offset 704 and a counter-mode routine pointer at offset 696. This is a step of the goal `AesGcmDebian.publicOk_ossl_prov_aes_hw_gcm_and_exists_provOk_v2`.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function armv8_aes_gcm_initkey of the compiled object libdefault-lib-cipher_aes_gcm_hw.o

import Definitions.hex_ed.hex_32.Def_AesGcmDebian_InitkeyNonNull

namespace AesGcmDebian

theorem internalOk_armv8_aes_gcm_initkey_nonNull_of_set_encrypt_key_gcm128_init (Rep : GcmRep)
    (hsk : publicOk "aes_v8_set_encrypt_key" (fun _ => setKeySpec))
    (hinit : publicOk "CRYPTO_gcm128_init" (gcmInitSpec Rep)) :
    internalOk "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]"
      (provInitkeyNonNullSpec (provRepOf Rep)) := by
  sorry

end AesGcmDebian
