-- Prove2me | Theorems.hex_b3.hex_39.Thm_AesGcmDebianCt_ctCallOk_generic_aes_gcm_cipher_update
-- name    : AesGcmDebianCt.ctCallOk_generic_aes_gcm_cipher_update
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T00:06:07.689138+00:00
-- url     : https://prove2.me/theorems/b33952c9-cee3-5e34-be60-6a2810c82645
-- title:
--   cipher_aes_gcm_hw.c, generic_aes_gcm_cipher_update — constant time in the data and the context's secrets (Debian's OpenSSL, AArch64)
-- statement:
--   The provider's `static` function `generic_aes_gcm_cipher_update(ctx, in, len, out)` (`x0`–`x3`) of `opensslDebianAesGcmCtLib` (Debian's AArch64 objects of OpenSSL 3.5.9, unmodified; a symbol of the code block, though not exported), the `cipherupdate` entry of the table `armv8_aes_gcm`, is constant-time at a call: `ctCallOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" 4 provUpdatePre provUpdatePub provUpdatePost` (bundle `AesGcmDebianCt_Calls`, with the preconditions and public data of bundle `AesGcmDebianCt_Spec`), under every placement and hook table with `EnvOk`.
--
--   In detail: take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same argument registers `x0`–`x3`, so the same `ctx`, `in`, `len` and `out`; every other register, the vector registers and the flags may differ. Suppose the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, `provUpdatePre pl` for its own ghost value $(pm, eb, io, x, o, ca, cap)$: the 88 owned parameter bytes $pm$ of the provider context at `ctx`, its 712 owned engine bytes $eb$ at `ctx + 248` with `EngOk` (the `GCM128_CONTEXT` there meets `CtxOk` with its key at `ctx + 704`, `ctr` is one of the two counter-mode routines, and the `AES_KEY` at `ctx + 704` has round count 10, 12 or 14), the `len` bytes $x$ at `in` (at most $2^{36}$, GCM's per-message limit; `NoSignedWrap`: not crossing $2^{63}$ with its start read as a signed number) and $o$ at `out` (in place when $io$ is `none`, otherwise separate buffers), the capability word readable (`armcapRes pl ca cap`) with `CapOk cap`, and a 368-byte stack frame. Suppose the two ghost values agree on the `enc` bit of $pm$, the public engine bytes (`engPubBytes`: the AAD and message lengths, `funcs.ghash`, `funcs.gmult`, `mres`, `ares`, `block`, `key`, `ctr` and the round count), $io$, $ca$ and $cap$. Then the two runs, followed past the return into whatever code runs next, are observationally equivalent (the same observations, and they stop together, under any two stopping conditions that agree on states with equal program counter, stack pointer and status) provided they are so from any two return states (`Ret`: at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet `provUpdatePost`: the same return value in the two runs; in each, the 88 parameter bytes unchanged, the engine (`provEng`, so still `EngOk`) with the same public engine bytes in the two runs, `len` bytes written at `out` (at `in` in place) and the input unchanged, the capability word unchanged and the 368-byte stack frame, in each run with the library's data objects in their initial state and the caller's frame. This holds whatever the data, the other parameter bytes and the engine's other bytes (`Yi`, `EKi`, `EK0`, `Xi`, `H`, `Htable`, `Xn`, the round keys).
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/cipher_aes_gcm_hw.c lines 61-124 (generic_aes_gcm_cipher_update)

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

theorem ctCallOk_generic_aes_gcm_cipher_update :
    ctCallOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" 4 provUpdatePre
      provUpdatePub provUpdatePost := by
  sorry

end AesGcmDebianCt
