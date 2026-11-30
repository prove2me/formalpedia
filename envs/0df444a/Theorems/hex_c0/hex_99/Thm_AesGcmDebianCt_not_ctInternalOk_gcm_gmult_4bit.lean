-- Prove2me | Theorems.hex_c0.hex_99.Thm_AesGcmDebianCt_not_ctInternalOk_gcm_gmult_4bit
-- name    : AesGcmDebianCt.not_ctInternalOk_gcm_gmult_4bit
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T00:47:39.773378+00:00
-- url     : https://prove2.me/theorems/c099b4dc-cf2b-538a-8e93-08b33ce02bd7
-- title:
--   OpenSSL's table-driven gcm_gmult_4bit is not constant-time (Debian's OpenSSL, AArch64)
-- statement:
--   The `static` function `gcm_gmult_4bit(Xi, Htable)` (`x0`, `x1`) of `AesGcmDebianCt.opensslDebianAesGcmCtLib` (Debian's AArch64 objects of OpenSSL 3.5.9, unmodified, bundle `AesGcmDebianCt_PlacedObj`), the table-driven GHASH multiplication of `crypto/modes/gcm128.c`, is not constant-time in the leakage model `Leakage.ct_subroutine_ok`: the judgment `ctInternalOk "gcm_gmult_4bit [libcrypto_lib_gcm128]" pre roPub` (bundle `AesGcmDebianCt_Spec`) fails, for the precondition `pre` that owns the 16 bytes $xi$ at `Xi` and has 256 bytes $ht$ at `Htable` (owned or read-only, by $ro$), with public data $ro$ alone, as for `gcm_gmult_v8`.
--
--   So there are a placement and a hook table meeting `EnvOk`, and two runs of the function from entry states that follow the calling convention, have the code loaded, agree on every register and satisfy `pre` with the same $ro$, whose observations differ. The function reads its table at offsets computed from the nibbles of `Xi` (and the data object `rem_4bit` at offsets computed from the running value), so two values of `Xi` give different addresses. OpenSSL's comment on this code, `crypto/modes/gcm128.c`, lines 64–66: “In "Shoup's" case it's not as trivial, but there is no reason to believe that it's resistant to cache-timing attack.” With `PMULL`, `CRYPTO_gcm128_init` installs `gcm_gmult_v8` instead, which is constant-time by the constant-time AES-GCM mission's milestone `AesGcmDebianCt.ctPublicCallOk_gcm_gmult_v8`.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, gcm_gmult_4bit of crypto/modes/gcm128.c (OpenSSL 3.5.9), compiled by Debian, is not constant-time: its table addresses depend on Xi, as the comment at gcm128.c lines 64-66 warns

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec

namespace AesGcmDebianCt

open Arm64 Arm64.Obj

theorem not_ctInternalOk_gcm_gmult_4bit :
    ¬ ctInternalOk "gcm_gmult_4bit [libcrypto_lib_gcm128]"
      (fun (_ : Placement) (g : Bool × List (BitVec 8) × List (BitVec 8)) (s0 : State) =>
        match g with
        | (ro, xi, ht) =>
          ⌜xi.length = 16 ∧ ht.length = 256⌝ ∗ (s0.readReg64 .x0 ↦ₛ xi) ∗
            AesGcmDebian.bytesIn ro (s0.readReg64 .x1) ht)
      roPub := by
  sorry

end AesGcmDebianCt
