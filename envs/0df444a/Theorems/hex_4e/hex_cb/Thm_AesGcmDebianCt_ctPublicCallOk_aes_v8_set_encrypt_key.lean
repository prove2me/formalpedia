-- Prove2me | Theorems.hex_4e.hex_cb.Thm_AesGcmDebianCt_ctPublicCallOk_aes_v8_set_encrypt_key
-- name    : AesGcmDebianCt.ctPublicCallOk_aes_v8_set_encrypt_key
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T23:41:22.537046+00:00
-- url     : https://prove2.me/theorems/4ecb961f-8284-45d8-ba0d-e3081ec6d857
-- title:
--   aesv8-armx.pl, aes_v8_set_encrypt_key — constant time in the AES key (Debian's OpenSSL, AArch64)
-- statement:
--   The exported function `aes_v8_set_encrypt_key(userKey, bits, key)` (`x0`, `w1`, `x2`) of `opensslDebianAesGcmCtLib` (Debian's AArch64 objects of OpenSSL 3.5.9, unmodified) is constant-time at a call: `ctPublicCallOk "aes_v8_set_encrypt_key" 3 setKeyPre setKeyPub setKeyPost` (bundle `AesGcmDebianCt_Calls`, with the preconditions and public data of bundle `AesGcmDebianCt_Spec`), under every placement and hook table with `EnvOk`.
--
--   In detail: take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same argument registers `x0`–`x2`, so the same `userKey`, `bits` and `key`; every other register, the vector registers and the flags may differ. Suppose the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, `setKeyPre` for its own ghost value $(ro, uk, ks)$: a 16-byte stack frame and, when the arguments are valid (`SetKeyArgsOk`: `userKey` and `key` nonzero, `bits` in `w1` equal to 128, 192 or 256), the `bits / 8` key bytes $uk$ at `userKey` (owned or read-only, by $ro$) and 244 owned bytes $ks$ at `key`. Suppose the two ghost values agree on $ro$. Then the two runs, followed past the return into whatever code runs next, are observationally equivalent (the same observations, and they stop together, under any two stopping conditions that agree on states with equal program counter, stack pointer and status) provided they are so from any two return states (`Ret`: at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet `setKeyPost`: when the arguments are valid in both runs (`SetKeyArgsOk`), the key bytes unchanged, 244 bytes written at `key` with `KsOk` and the same round count in the two runs, and the 16-byte stack frame; when they are not, nothing, in each run with the library's data objects in their initial state and the caller's frame. This holds whatever the key and the old contents at `key`. With invalid arguments nothing but the stack frame is owned, and the statement covers the refusals as well.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/aes/asm/aesv8-armx.pl lines 124-140 (aes_v8_set_encrypt_key)

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

theorem ctPublicCallOk_aes_v8_set_encrypt_key :
    ctPublicCallOk "aes_v8_set_encrypt_key" 3 setKeyPre setKeyPub setKeyPost := by
  sorry

end AesGcmDebianCt
