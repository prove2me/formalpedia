-- Prove2me | Theorems.hex_53.hex_1c.Thm_AesGcmDebianAll_ghashWord_pmull_of_gcmOk_v2
-- name    : AesGcmDebianAll.ghashWord_pmull_of_gcmOk_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T09:42:49.307665+00:00
-- url     : https://prove2.me/theorems/531ce6b2-b243-5004-b3c6-8e2aff7d0b2b
-- title:
--   A GCM128 context holding the PMULL GHASH function, and ownable with a 16-byte buffer and a 1888-byte stack frame, was keyed for the PMULL configuration, given the every-CPU gcm128 contracts
-- statement:
--   For every representation $Rep$ of `GCM128_CONTEXT` with `AesGcmDebianAll.GcmOk Rep` (the every-CPU contracts of the `gcm128.c` functions in Debian's OpenSSL 3.5.9 AArch64 object code, bundle `AesGcmDebianAll_Spec`): for every configuration $cfg$ (`GcmCfg`), placement $pl$ and hooks $ex$ with `EnvOk pl ex`, and every memory $m$ in which the code of the placed library is loaded (`CodeLoaded`) and which holds, separately and with every owned byte below $2^{48}$ (`UserSpace.within`), the 448 bytes $cb$ at $ctx$ (owned), the bytes $kb$ at $ks$ (owned, or read-only when $roK$), 16 owned bytes at $a$, the 1888 owned bytes below a 16-byte-aligned address $sp$, and the library's read-only data objects (`roData pl`), together with any frame $R$: if $Rep$ represents the state $\langle key, some\ iv, A, ct\rangle$ by the bytes $cb$ at $ctx$ for $cfg$ with the `AES_KEY` at $ks$, $|cb| = 448$, `KeyOk cfg.impl key kb`, $|ct| + 16 \le 2^{36} - 32$ (counting $ct$ as the empty string when `none`), and the 8 little-endian bytes of $cb$ at offset 360 (the `ghash` function pointer of `funcs`) are the address of `gcm_ghash_v8` under $pl$, then $cfg$ has `pmull = true`.
--
--   This corrects `AesGcmDebianAll.ghashWord_pmull_of_gcmOk`, which has no hypothesis placing the context where a contract can own it. Every contract of `GcmOk` owns the context below $2^{48}$, so `GcmOk` says nothing about what a representation holds at a context no precondition can own (at or above $2^{48}$, say), and that statement asks for a conclusion there.
--
--   The reason it holds: with `pmull = false`, the contract of `CRYPTO_gcm128_decrypt_ctr32` must hold, for 16 bytes in place at $a$ with stack pointer $sp$, on a CPU that reports FP, Advanced SIMD and AES but not PMULL. On every path the code takes from these bytes, it calls the function stored at offset 360, here `gcm_ghash_v8`, before the CTR function and before any other function pointer of the context. The first PMULL instruction there raises SIGILL on that CPU. The only other exit, the message-length check, returns $-1$, which the contract does not allow.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, crypto/modes/gcm128.c, CRYPTO_gcm128_init (gcm_get_funcs: the PMULL GHASH functions gcm_*_v8 are installed exactly when ARMV8_PMULL is set) and CRYPTO_gcm128_decrypt_ctr32 (GHASH before the CTR stream), consequence of the every-CPU gcm128 contracts GcmOk (bundle AesGcmDebianAll_Spec); corrects ghashWord_pmull_of_gcmOk (f1ee20e0)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

open Arm64 Arm64.Obj AesGcmDebian

namespace AesGcmDebianAll

theorem ghashWord_pmull_of_gcmOk_v2 (Rep : GcmRep) (h : GcmOk Rep) :
    ∀ (cfg : GcmCfg) (pl : Placement) (ex : String → Option (State → State)) (m : Memory)
      (ctx ks a sp : BitVec 64) (roK : Bool) (cb kb key iv A : List (BitVec 8))
      (ct : Option (List (BitVec 8))) (R : SepProp),
      EnvOk pl ex →
      (opensslDebianAesGcmAllLib.program pl ex).CodeLoaded m →
      (m ⊨ UserSpace.within ((ctx ↦ₛ cb) ∗ bytesIn roK ks kb ∗ memRegion a 16 ∗
          memRegion (sp - 1888#64) 1888 ∗ roData pl) ∗ R) →
      sp &&& 15#64 = 0#64 →
      Rep cfg pl ctx ks cb ⟨key, some iv, A, ct⟩ → cb.length = 448 → KeyOk cfg.impl key kb →
      (ct.getD []).length + 16 ≤ 2 ^ 36 - 32 →
      uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_v8").toNat →
      cfg.pmull = true := by
  sorry

end AesGcmDebianAll
