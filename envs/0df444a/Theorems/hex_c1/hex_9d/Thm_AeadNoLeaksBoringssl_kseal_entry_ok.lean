-- Prove2me | Theorems.hex_c1.hex_9d.Thm_AeadNoLeaksBoringssl_kseal_entry_ok
-- name    : AeadNoLeaksBoringssl.kseal_entry_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T03:10:27.092544+00:00
-- url     : https://prove2.me/theorems/c19dcde7-0829-5f80-a60f-36d3072ccdc9
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_seal — the prologue
-- statement:
--   From the entry of `chacha20_poly1305_seal`, the run reaches the return, given the two paths it branches to: inputs of at most 128 bytes (`KS128`) and longer ones (`KInit5`).
--
--   A step of the proof of `AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_seal`, split out to fit the verifier's limits. `Reach cpu p s Q` (bundle `AeadNoLeaksBoringssl_KsealCarve`) says that a run from `s` reaches a state satisfying `Q` with the execution trace of `s`, so the function makes no allocation.
--
--   ```lean
--   theorem AeadNoLeaksBoringssl.kseal_entry_ok (c : Ctx) (hc : Hyp c) (hi : KInit5 c) (hs : KS128 c) :
--       Reach c.cpu c.p c.s0 c.Q
--   ```
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl: chacha20_poly1305_seal

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_1c.hex_54.Def_AeadNoLeaksBoringssl_KsealCarve

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
open AeadNoLeaksK9S
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern AeadNoLeaksK9Kern.W
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem AeadNoLeaksBoringssl.kseal_entry_ok (c : Ctx) (hc : Hyp c) (hi : KInit5 c) (hs : KS128 c) :
    Reach c.cpu c.p c.s0 c.Q := by
  sorry
