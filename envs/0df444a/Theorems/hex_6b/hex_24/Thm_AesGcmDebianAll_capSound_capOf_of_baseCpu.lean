-- Prove2me | Theorems.hex_6b.hex_24.Thm_AesGcmDebianAll_capSound_capOf_of_baseCpu
-- name    : AesGcmDebianAll.capSound_capOf_of_baseCpu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:03:59.61192+00:00
-- url     : https://prove2.me/theorems/6b24f8a1-65f7-51a2-9e13-32799fba5092
-- title:
--   armcap.c, OPENSSL_cpuid_setup — the capability word it computes from the CPU claims only features the CPU has
-- statement:
--   For every CPU `cpu` reporting FP and Advanced SIMD (`BaseCpu cpu`), `CapSound cpu (capOf cpu)` (bundle `AesGcmDebianAll_Cpu`). `capOf cpu` is the capability word `OPENSSL_cpuid_setup` computes when `OPENSSL_armcap` is unset: from `AT_HWCAP` and `AT_HWCAP2` (`capHw`: when `HWCAP_ASIMD` is set, `ARMV7_NEON` and the bits of AES, PMULL, SHA1, SHA2, SM4, SHA512, CPUID, SM3 and SHA3; in any case SVE, SVE2 and RNG), and, when `ARMV8_SHA3` is set, the bits `ARMV8_UNROLL8_EOR3` (12), `ARMV8_UNROLL12_EOR3` (16) and `ARMV8_HAVE_SHA3_AND_WORTH_USING` (15) for the CPU models of `capModel`, read from the low 32 bits of `MIDR_EL1` when `ARMV8_CPUID` is set and from 0 otherwise (`midrOf`). `CapSound cpu cap`: bit 0 implies FP and Advanced SIMD, bit 2 AES, bit 5 PMULL, bits 12 and 16 SHA3.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/armcap.c lines 254–445 (OPENSSL_cpuid_setup)

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu

namespace AesGcmDebianAll

theorem capSound_capOf_of_baseCpu (cpu : Arm64.V2.Cpu) (hcpu : BaseCpu cpu) :
    CapSound cpu (capOf cpu) := by
  sorry

end AesGcmDebianAll
