-- Prove2me | Theorems.hex_be.hex_93.Thm_AesGcmDebianAll_exists_placement_hooks
-- name    : AesGcmDebianAll.exists_placement_hooks
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:46:41.216196+00:00
-- url     : https://prove2.me/theorems/be93afd2-5c5c-5f1b-bd73-0e94b388ecef
-- title:
--   The hypotheses of the every-CPU correctness judgments for Debian OpenSSL's AArch64 AES-GCM code can all be met, on every CPU
-- statement:
--   For every CPU `cpu` of semantics v2 (`Arm64.V2.Cpu`: the `AT_HWCAP` and `AT_HWCAP2` words Linux reports and the emulated `MIDR_EL1`) there are a placement $pl$ of `AesGcmDebianAll.opensslDebianAesGcmAllLib` (eleven objects of Debian's OpenSSL 3.5.9-1~deb13u1 `libcrypto.a` for arm64, one text block, bundle `AesGcmDebianAll_PlacedObj`), a hook table $X$, answers $aux$ of `getauxval`, an environment $env$, a locale's white-space predicate $isSpace$ and an `errno` address $ea$ such that:
--   - `AesGcmDebianAll.EnvOk pl X`: $pl$ is `Placeable`; `GotRelaxed` ($pl$ relaxes every GOT access of the text block); `HooksOk` ($X$'s `memcpy` hook meets both `VerifiedLibraries.Musl.cryptoMemcpySpec` and `cryptoMemcpyROSpec`, its `memset` hook meets `cryptoMemsetSpec`); and `Link.PlacedLib.LinkOk`;
--   - `AesGcmDebianAll.StartupHooks aux env isSpace ea X`: $X$'s `getauxval`, `getenv` and `strtoul` hooks meet glibc's contracts `Glibc.getauxvalSpec aux ea`, `Glibc.getenvSpec env` and `Glibc.strtoulSpec isSpace ea`;
--   - $aux$ reports `cpu`: `aux 16 = some cpu.hwcap` (`AT_HWCAP`) and `aux 26 = some cpu.hwcap2` (`AT_HWCAP2`);
--   - `Glibc.EnvironOk env`: $env$ is an environment a process can have.
--
--   Every judgment of the bundle `AesGcmDebianAll_Spec` (`internalOk`, `publicOk`) quantifies over the placements and hook tables with `EnvOk`, and `StartupOk`, the contract of `OPENSSL_cpuid_setup`, additionally over the hooks, answers and environments of the last three conditions for its CPU, so the mission's theorems stated with them do not hold vacuously on any CPU.
--   $$\forall\, cpu,\ \exists\, pl\ X\ aux\ env\ isSpace\ ea,\ \mathrm{EnvOk}(pl, X) \wedge \mathrm{StartupHooks}(aux, env, isSpace, ea, X) \wedge aux(16) = cpu.hwcap \wedge aux(26) = cpu.hwcap2 \wedge \mathrm{EnvironOk}(env)$$
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, non-vacuity of the hypotheses of the every-CPU correctness judgments of its AArch64 AES-GCM object code and start-up code (bundle AesGcmDebianAll_Spec): for every CPU, some placement, hook table, getauxval answers reporting that CPU, environment, locale and errno address meet EnvOk, StartupHooks and Glibc.EnvironOk

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem exists_placement_hooks (cpu : Arm64.V2.Cpu) :
    ∃ (pl : Arm64.Obj.Placement) (externs : String → Option (Arm64.State → Arm64.State))
      (aux : BitVec 64 → Option (BitVec 64)) (env : Glibc.Environ)
      (isSpace : BitVec 8 → Bool) (ea : BitVec 64),
      EnvOk pl externs ∧ StartupHooks aux env isSpace ea externs ∧
        aux 16#64 = some cpu.hwcap ∧ aux 26#64 = some cpu.hwcap2 ∧ Glibc.EnvironOk env := by
  sorry

end AesGcmDebianAll
