-- Prove2me | Theorems.hex_a4.hex_70.Thm_AeadNoLeaksBoringssl_kopen_TL_tail128
-- name    : AeadNoLeaksBoringssl.kopen_TL_tail128
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T03:10:33.638873+00:00
-- url     : https://prove2.me/theorems/a4702167-8977-5dc0-8462-c7d29efcc519
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_open — the 128-byte tail
-- statement:
--   A remainder of 65 to 128 bytes reaches the return, given the 64-byte loop (`KT64`).
--
--   A step of the proof of `AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_open`, split out to fit the verifier's limits. `Reach cpu p s Q` (bundle `AeadNoLeaksBoringssl_KopenCarve`) says that a run from `s` reaches a state satisfying `Q` with the execution trace of `s`, so the function makes no allocation.
--
--   ```lean
--   theorem AeadNoLeaksBoringssl.kopen_TL_tail128 (c : Ctx) (hc : Hyp c) (h64 : KT64 c) {k : Nat} (X : State) (C : Core c k X)
--       (hpc : X.pc = c.pcAt 0xa0c) (hk : k % 64 = 0) (hkn : k + 64 < c.n) (hle : c.n - k ≤ 128)
--       (hx3 : X.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 k)
--       (hx4 : X.regs.regs 4#5 = BitVec.ofNat 64 ((c.n - k) / 16)) (hpo : Poly c (c.x.take k) X) :
--       Reach c.cpu c.p X c.Q
--   ```
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl: chacha20_poly1305_open

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_dd.hex_7c.Def_AeadNoLeaksBoringssl_KopenCarve

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open AeadNoLeaksK10O AeadNoLeaksK10O.TL
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern KM O128 ML TM
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem AeadNoLeaksBoringssl.kopen_TL_tail128 (c : Ctx) (hc : Hyp c) (h64 : KT64 c) {k : Nat} (X : State) (C : Core c k X)
    (hpc : X.pc = c.pcAt 0xa0c) (hk : k % 64 = 0) (hkn : k + 64 < c.n) (hle : c.n - k ≤ 128)
    (hx3 : X.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 k)
    (hx4 : X.regs.regs 4#5 = BitVec.ofNat 64 ((c.n - k) / 16)) (hpo : Poly c (c.x.take k) X) :
    Reach c.cpu c.p X c.Q := by
  sorry
