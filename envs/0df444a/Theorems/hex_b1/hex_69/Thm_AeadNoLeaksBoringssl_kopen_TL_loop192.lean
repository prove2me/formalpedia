-- Prove2me | Theorems.hex_b1.hex_69.Thm_AeadNoLeaksBoringssl_kopen_TL_loop192
-- name    : AeadNoLeaksBoringssl.kopen_TL_loop192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T03:10:33.748265+00:00
-- url     : https://prove2.me/theorems/b1697103-abb1-5dcd-a702-ce88b5f9d7fb
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_open — the rounds of the 192-byte tail
-- statement:
--   The rounds of the tail of more than 128 bytes, with the Poly1305 blocks interleaved.
--
--   A step of the proof of `AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_open`, split out to fit the verifier's limits. `Reach cpu p s Q` (bundle `AeadNoLeaksBoringssl_KopenCarve`) says that a run from `s` reaches a state satisfying `Q` with the execution trace of `s`, so the function makes no allocation.
--
--   ```lean
--   theorem AeadNoLeaksBoringssl.kopen_TL_loop192 (c : Ctx) (hc : Hyp c) {k m : Nat} (KX : ∀ s', H192 c k m s' → Reach c.cpu c.p s' c.Q) :
--       ∀ n d h e6 e7 s, 10 - d ≤ n → d < 10 → L192 c k m d h e6 e7 s → A192 c k m d h e6 e7 →
--         Reach c.cpu c.p s c.Q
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

theorem AeadNoLeaksBoringssl.kopen_TL_loop192 (c : Ctx) (hc : Hyp c) {k m : Nat} (KX : ∀ s', H192 c k m s' → Reach c.cpu c.p s' c.Q) :
    ∀ n d h e6 e7 s, 10 - d ≤ n → d < 10 → L192 c k m d h e6 e7 s → A192 c k m d h e6 e7 →
      Reach c.cpu c.p s c.Q := by
  sorry
