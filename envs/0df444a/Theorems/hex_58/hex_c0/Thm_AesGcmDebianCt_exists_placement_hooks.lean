-- Prove2me | Theorems.hex_58.hex_c0.Thm_AesGcmDebianCt_exists_placement_hooks
-- name    : AesGcmDebianCt.exists_placement_hooks
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T00:47:39.738133+00:00
-- url     : https://prove2.me/theorems/58c0bfd1-7b8b-5946-b8fc-5afd11c5a0e8
-- title:
--   The hypotheses of the constant-time judgments for Debian OpenSSL's AArch64 AES-GCM code can all be met
-- statement:
--   There are a placement $pl$ of `AesGcmDebianCt.opensslDebianAesGcmCtLib` (eight objects of Debian's OpenSSL 3.5.9-1~deb13u1 `libcrypto.a` for arm64, one text block, bundle `AesGcmDebianCt_PlacedObj`), a hook table $X$ and a 32-bit word $cap$ such that `AesGcmDebianCt.EnvOk pl X` and `AesGcmDebian.CapOk cap` hold. `EnvOk` is the conjunction of: $pl$ is `Placeable`; `GotLocalRelaxed` ($pl$ relaxes every GOT access to a function of the text block); `ArmcapUniform` (every GOT access to `OPENSSL_armcap_P` is treated alike); `MemcpyOk` ($X$'s `memcpy` hook meets both `VerifiedLibraries.Musl.cryptoMemcpySpec` and `cryptoMemcpyROSpec`); `MemsetOk` (its `memset` hook meets `cryptoMemsetSpec`); and `Link.PlacedLib.LinkOk`. `CapOk cap` says bits 2, 5 and 12 of $cap$ are set. Every judgment of the bundle `AesGcmDebianCt_Spec` (`ctInternalOk`, `ctPublicOk`) quantifies over the placements and hook tables with `EnvOk`, and the preconditions that read the capability word ask for `CapOk`, so the constant-time theorems stated with them do not hold vacuously. The two conjuncts are independent: $cap$ does not depend on $pl$ or $X$.
--   $$\exists\, pl\ X\ cap,\ \mathrm{EnvOk}(pl, X) \wedge \mathrm{CapOk}(cap)$$
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, non-vacuity of the hypotheses of the constant-time judgments of its AArch64 AES-GCM object code (bundle AesGcmDebianCt_Spec): some placement, hook table and capability word meet EnvOk and CapOk

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec

namespace AesGcmDebianCt

open Arm64 Arm64.Obj

theorem exists_placement_hooks :
    ∃ (pl : Placement) (externs : String → Option (State → State)) (cap : BitVec 32),
      EnvOk pl externs ∧ AesGcmDebian.CapOk cap := by
  sorry

end AesGcmDebianCt
