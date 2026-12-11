-- Prove2me | Theorems.hex_5c.hex_15.Thm_AeadNoLeaksBoringssl_kopen_O128_loop
-- name    : AeadNoLeaksBoringssl.kopen_O128_loop
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T03:10:35.070464+00:00
-- url     : https://prove2.me/theorems/5c155f74-277e-5816-ab77-e3c834818483
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_open — the rounds of the short path
-- statement:
--   The ten double rounds on the path for at most 128 bytes: every continuation reached from the loop exit is reached.
--
--   A step of the proof of `AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_open`, split out to fit the verifier's limits. `Reach cpu p s Q` (bundle `AeadNoLeaksBoringssl_KopenCarve`) says that a run from `s` reaches a state satisfying `Q` with the execution trace of `s`, so the function makes no allocation.
--
--   ```lean
--   theorem AeadNoLeaksBoringssl.kopen_O128_loop (c : Ctx) (hc : Hyp c) (s1 : State) (h26 : s1.vregs.regs 26#5 = rol8C)
--       (hal : s1.spAligned = true) (Q : State → Prop)
--       (hx : ∀ s, RInv c s1 0x111c 10 s → Reach c.cpu c.p s Q) :
--       ∀ s, RInv c s1 0xf7c 0 s → Reach c.cpu c.p s Q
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
set_option maxHeartbeats 1000000
open AeadNoLeaksK10O AeadNoLeaksK10O.O128
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem AeadNoLeaksBoringssl.kopen_O128_loop (c : Ctx) (hc : Hyp c) (s1 : State) (h26 : s1.vregs.regs 26#5 = rol8C)
    (hal : s1.spAligned = true) (Q : State → Prop)
    (hx : ∀ s, RInv c s1 0x111c 10 s → Reach c.cpu c.p s Q) :
    ∀ s, RInv c s1 0xf7c 0 s → Reach c.cpu c.p s Q := by
  sorry
