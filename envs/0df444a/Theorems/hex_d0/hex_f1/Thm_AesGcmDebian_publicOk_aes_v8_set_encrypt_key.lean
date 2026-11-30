-- Prove2me | Theorems.hex_d0.hex_f1.Thm_AesGcmDebian_publicOk_aes_v8_set_encrypt_key
-- name    : AesGcmDebian.publicOk_aes_v8_set_encrypt_key
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T15:57:03.737315+00:00
-- url     : https://prove2.me/theorems/d0f18317-076d-5797-b6c6-0e7460783dd8
-- title:
--   FIPS 197 §5.2 — aes_v8_set_encrypt_key writes KeyExpansion() for 128-, 192- and 256-bit keys, and returns −2 or −1 on a bad bit count or a null pointer
-- statement:
--   Total correctness of the exported function `aes_v8_set_encrypt_key(userKey, bits, key)` (`x0`, `w1`, `x2`) in Debian's AArch64 object code of OpenSSL's `aesv8-armx.pl`, as a conjunction of three contracts, each `publicOk` (bundle `AesGcmDebian_Spec`): for every placement of `opensslDebianAesGcmLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's data objects lent and handed back unchanged.
--   - `setKeySpec`, ghost $(ro, uk, ks)$. **Before:** the key bytes $uk$, of length 16, 24 or 32, at `userKey` (owned or read-only), the low 32 bits of `x1` equal to $8|uk|$, both pointers nonzero, 244 owned bytes $ks$ at `key`, and a 16-byte stack frame. **After:** `w0` $= 0$, $uk$ handed back, and at `key` 244 bytes $ks'$ with `KeySchedOk uk ks'`: the first $16(Nr + 1)$ bytes are FIPS 197's expanded key `expandedKey uk` and bytes 240–243 hold $Nr$ (10, 12 or 14) little-endian.
--   - `setKeyBadBitsSpec`. **Before:** both pointers nonzero, the low 32 bits of `x1` none of 128, 192, 256, a 16-byte frame. **After:** `w0` $= -2$ ($\mathtt{0xfffffffe}$); no memory but the frame is owned, so none other is touched.
--   - `setKeyNullSpec`. **Before:** `userKey` or `key` zero, a 16-byte frame. **After:** `w0` $= -1$.
-- source:
--   NIST, Advanced Encryption Standard (AES), FIPS 197, updated May 9, 2023 (https://doi.org/10.6028/NIST.FIPS.197-upd1), §5.2, KeyExpansion() (p. 17), implemented by aes_v8_set_encrypt_key of crypto/aes/asm/aesv8-armx.pl in Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

namespace AesGcmDebian

theorem publicOk_aes_v8_set_encrypt_key :
    publicOk "aes_v8_set_encrypt_key" (fun _ => setKeySpec) ∧
    publicOk "aes_v8_set_encrypt_key" (fun _ => setKeyBadBitsSpec) ∧
    publicOk "aes_v8_set_encrypt_key" (fun _ => setKeyNullSpec) := by
  sorry

end AesGcmDebian
