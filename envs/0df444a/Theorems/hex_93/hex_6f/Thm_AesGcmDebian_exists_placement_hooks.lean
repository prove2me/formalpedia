-- Prove2me | Theorems.hex_93.hex_6f.Thm_AesGcmDebian_exists_placement_hooks
-- name    : AesGcmDebian.exists_placement_hooks
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T20:43:11.623141+00:00
-- url     : https://prove2.me/theorems/936f1908-fb6a-5cc4-87e1-7ddf07710540
-- title:
--   The hypotheses of the contracts of Debian OpenSSL's AArch64 AES-GCM code can all be met
-- statement:
--   There are a placement $pl$ of `AesGcmDebian.opensslDebianAesGcmLib` (seven objects of Debian's OpenSSL 3.5.9-1~deb13u1 `libcrypto.a` for arm64, one text block, bundle `AesGcmDebian_PlacedObj`), a hook table $X$ and a 32-bit word $cap$ such that `EnvOk pl X` and `CapOk cap` hold. `EnvOk` is the conjunction of: $pl$ is `Placeable`; `GotLocalRelaxed` ($pl$ relaxes every GOT access to a function of the text block); `ArmcapUniform` (every GOT access to `OPENSSL_armcap_P` is treated alike); `HooksOk` ($X$'s `memcpy` hook meets both `VerifiedLibraries.Musl.cryptoMemcpySpec` and `cryptoMemcpyROSpec`, its `memset` hook meets `cryptoMemsetSpec`, its `CRYPTO_memcmp` hook meets `cryptoBcmpSpec`); and `Link.PlacedLib.LinkOk`. `CapOk cap` says bits 2, 5 and 12 of $cap$ are set. Every contract of the bundle `AesGcmDebian_Spec` is stated under `EnvOk` (through `internalOk` and `publicOk`), and those that read the capability word also under `CapOk`, so they do not hold vacuously. The two conjuncts are independent: $cap$ does not depend on $pl$ or $X$.
--
--   A witness: the code at `0x100000`; the four data objects at `0x120000`, `0x120100`, `0x120200` and `0x120300`; `OPENSSL_armcap_P` at `0x121000`; the external functions at distinct addresses from `0x130000` to `0x130700`; every GOT access of the text block (those to `OPENSSL_armcap_P` included) relaxed to `NOP` + `ADR`. The `memcpy` hook copies the `x2` bytes at `x1` to `x0`, the `memset` hook writes `x2` copies of the low byte of `x1` at `x0`, and the `CRYPTO_memcmp` hook sets `x0` to $0$ if the `x2` bytes at `x0` and `x1` agree and to $1$ otherwise; each then continues at the address in `x30`. Every other name has no hook. The word is $cap = \mathtt{0x1024}$.
--   $$\exists\, pl\ X\ cap,\ \mathrm{EnvOk}(pl, X) \wedge \mathrm{CapOk}(cap)$$
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, non-vacuity of the hypotheses of the contracts of its AArch64 AES-GCM object code (bundle AesGcmDebian_Spec): some placement, hook table and capability word meet EnvOk and CapOk

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

namespace AesGcmDebian

open Arm64 Arm64.Obj

theorem exists_placement_hooks :
    ∃ (pl : Placement) (externs : String → Option (State → State)) (cap : BitVec 32),
      EnvOk pl externs ∧ CapOk cap := by
  sorry

end AesGcmDebian
