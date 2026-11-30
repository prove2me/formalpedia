-- Prove2me | Theorems.hex_90.hex_c8.Thm_AesGcmDebianCt_ctPublicCallOk_gcm_init_v8
-- name    : AesGcmDebianCt.ctPublicCallOk_gcm_init_v8
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T23:47:53.693854+00:00
-- url     : https://prove2.me/theorems/90c8aac2-5e03-55f8-adbe-aa2a2537945e
-- title:
--   ghashv8-armx.pl, gcm_init_v8 — constant time in the hash key H (Debian's OpenSSL, AArch64)
-- statement:
--   The exported function `gcm_init_v8(Htable, H)` (`x0`, `x1`) of `opensslDebianAesGcmCtLib` (Debian's AArch64 objects of OpenSSL 3.5.9, unmodified) is constant-time at a call: `ctPublicCallOk "gcm_init_v8" 2 initV8Pre roPub initV8Post` (bundle `AesGcmDebianCt_Calls`, with the preconditions and public data of bundle `AesGcmDebianCt_Spec`), under every placement and hook table with `EnvOk`.
--
--   In detail: take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same argument registers `x0`, `x1`, so the same `Htable` and `H`; every other register, the vector registers and the flags may differ. Suppose the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, `initV8Pre` for its own ghost value $(ro, ht, h)$: 192 owned bytes $ht$ at `Htable` and the 16 bytes $h$ at `H` (owned or read-only, by $ro$). Suppose the two ghost values agree on $ro$. Then the two runs, followed past the return into whatever code runs next, are observationally equivalent (the same observations, and they stop together, under any two stopping conditions that agree on states with equal program counter, stack pointer and status) provided they are so from any two return states (`Ret`: at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet `initV8Post`: 192 bytes written at `Htable` and the 16 bytes at `H` unchanged, in each run with the library's data objects in their initial state and the caller's frame. This holds whatever $h$ and the old table bytes. No stack is used.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/asm/ghashv8-armx.pl lines 96-103 (gcm_init_v8)

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

theorem ctPublicCallOk_gcm_init_v8 :
    ctPublicCallOk "gcm_init_v8" 2 initV8Pre roPub initV8Post := by
  sorry

end AesGcmDebianCt
