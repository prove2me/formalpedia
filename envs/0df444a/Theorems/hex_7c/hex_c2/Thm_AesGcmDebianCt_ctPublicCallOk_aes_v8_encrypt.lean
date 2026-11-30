-- Prove2me | Theorems.hex_7c.hex_c2.Thm_AesGcmDebianCt_ctPublicCallOk_aes_v8_encrypt
-- name    : AesGcmDebianCt.ctPublicCallOk_aes_v8_encrypt
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T23:46:11.952335+00:00
-- url     : https://prove2.me/theorems/7cc28c6b-179a-475b-ae8f-f715e6a11ea6
-- title:
--   aesv8-armx.pl, aes_v8_encrypt — constant time in the block and the round keys (Debian's OpenSSL, AArch64)
-- statement:
--   The exported function `aes_v8_encrypt(in, out, key)` (`x0`–`x2`) of `opensslDebianAesGcmCtLib` (Debian's AArch64 objects of OpenSSL 3.5.9, unmodified) is constant-time at a call: `ctPublicCallOk "aes_v8_encrypt" 3 encryptPre encryptPub encryptPost` (bundle `AesGcmDebianCt_Calls`, with the preconditions and public data of bundle `AesGcmDebianCt_Spec`), under every placement and hook table with `EnvOk`.
--
--   In detail: take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same argument registers `x0`–`x2`, so the same `in`, `out` and `key`; every other register, the vector registers and the flags may differ. Suppose the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, `encryptPre` for its own ghost value $(io, roK, ks, p, o)$: the 16-byte block $p$ at `in` and 16 bytes $o$ at `out` (in place when $io$ is `none`, otherwise separate buffers with the input read-only or owned), and 244 bytes $ks$ at `key` (owned or read-only, by $roK$) whose round count, the 32-bit word at offset 240, is 10, 12 or 14 (`KsOk`). Suppose the two ghost values agree on $io$, $roK$ and the round count. Then the two runs, followed past the return into whatever code runs next, are observationally equivalent (the same observations, and they stop together, under any two stopping conditions that agree on states with equal program counter, stack pointer and status) provided they are so from any two return states (`Ret`: at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet `encryptPost`: 16 bytes written at `out` (at `in` in place), the block and the key bytes unchanged (`encryptRet`), in each run with the library's data objects in their initial state and the caller's frame. This holds whatever the block, the output bytes and the round keys. No stack is used, and the round keys need not be the schedule of any key.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/gcm128.c line 605 (the block function of gcm128), implemented by aes_v8_encrypt of crypto/aes/asm/aesv8-armx.pl in Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

theorem ctPublicCallOk_aes_v8_encrypt :
    ctPublicCallOk "aes_v8_encrypt" 3 encryptPre encryptPub encryptPost := by
  sorry

end AesGcmDebianCt
