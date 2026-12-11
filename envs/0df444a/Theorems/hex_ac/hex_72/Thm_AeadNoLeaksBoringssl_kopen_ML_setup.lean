-- Prove2me | Theorems.hex_ac.hex_72.Thm_AeadNoLeaksBoringssl_kopen_ML_setup
-- name    : AeadNoLeaksBoringssl.kopen_ML_setup
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T03:10:28.50985+00:00
-- url     : https://prove2.me/theorems/ac721f60-583d-55b2-8c5f-791499158402
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_open — the head of the main loop
-- statement:
--   The set-up of a pass of the main loop, up to the round loop.
--
--   A step of the proof of `AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_open`, split out to fit the verifier's limits. `Reach cpu p s Q` (bundle `AeadNoLeaksBoringssl_KopenCarve`) says that a run from `s` reaches a state satisfying `Q` with the execution trace of `s`, so the function makes no allocation.
--
--   ```lean
--   theorem AeadNoLeaksBoringssl.kopen_ML_setup (c : Ctx) (hc : Hyp c) {k : Nat} (s : State) (hi : MainInv c k false s) (u : State)
--       (X0 : SF c s u 16984 s.regs.regs s.vregs.regs) {Q : State → Prop}
--       (K : ∀ s', Core c k s' → s'.pc = c.env.pl.base + BitVec.ofNat 64 17052 →
--         s'.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 k → vlist s' = cols0 c k → hrow s' = rows0 c k →
--         Poly c (c.x.take k) s' → (∀ i : BitVec 5, i ≠ 5#5 → i ≠ 11#5 → s'.regs.regs i = s.regs.regs i) →
--         Reach c.cpu c.p s' Q) :
--       Reach c.cpu c.p u Q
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
open AeadNoLeaksK10O AeadNoLeaksK10O.ML
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern KM
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem AeadNoLeaksBoringssl.kopen_ML_setup (c : Ctx) (hc : Hyp c) {k : Nat} (s : State) (hi : MainInv c k false s) (u : State)
    (X0 : SF c s u 16984 s.regs.regs s.vregs.regs) {Q : State → Prop}
    (K : ∀ s', Core c k s' → s'.pc = c.env.pl.base + BitVec.ofNat 64 17052 →
      s'.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 k → vlist s' = cols0 c k → hrow s' = rows0 c k →
      Poly c (c.x.take k) s' → (∀ i : BitVec 5, i ≠ 5#5 → i ≠ 11#5 → s'.regs.regs i = s.regs.regs i) →
      Reach c.cpu c.p s' Q) :
    Reach c.cpu c.p u Q := by
  sorry
