-- Prove2me | Theorems.hex_4d.hex_64.Thm_AeadNoLeaksBoringssl_kopen_Entry_entry_ok
-- name    : AeadNoLeaksBoringssl.kopen_Entry_entry_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T03:10:30.531684+00:00
-- url     : https://prove2.me/theorems/4d64ab22-f13c-5464-ad54-9eb8e2e7f8b0
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_open — the prologue
-- statement:
--   From the entry of `chacha20_poly1305_open`, the run reaches the return, given the two paths it branches to: the Poly1305 key block for long inputs (`KKey`) and the path for at most 128 bytes (`K128`).
--
--   A step of the proof of `AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_open`, split out to fit the verifier's limits. `Reach cpu p s Q` (bundle `AeadNoLeaksBoringssl_KopenCarve`) says that a run from `s` reaches a state satisfying `Q` with the execution trace of `s`, so the function makes no allocation.
--
--   ```lean
--   theorem AeadNoLeaksBoringssl.kopen_Entry_entry_ok (c : Ctx) (hc : Hyp c) (hk : KKey c) (hs : K128 c) : Reach c.cpu c.p c.s0 c.Q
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
open AeadNoLeaksK10O
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern AeadNoLeaksK10Kern.W
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem AeadNoLeaksBoringssl.kopen_Entry_entry_ok (c : Ctx) (hc : Hyp c) (hk : KKey c) (hs : K128 c) : Reach c.cpu c.p c.s0 c.Q := by
  sorry
