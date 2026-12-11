-- Prove2me | Theorems.hex_52.hex_10.Thm_AeadNoLeaksBoringssl_kopen_tail_ok
-- name    : AeadNoLeaksBoringssl.kopen_tail_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T03:10:33.54092+00:00
-- url     : https://prove2.me/theorems/52101694-b970-58ca-afd0-98e185b7fb99
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_open — the tail
-- statement:
--   The tail after the main loop reaches the return, given the finalization (`KFin`) and the 64-byte loop (`KT64`).
--
--   A step of the proof of `AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_open`, split out to fit the verifier's limits. `Reach cpu p s Q` (bundle `AeadNoLeaksBoringssl_KopenCarve`) says that a run from `s` reaches a state satisfying `Q` with the execution trace of `s`, so the function makes no allocation.
--
--   ```lean
--   theorem AeadNoLeaksBoringssl.kopen_tail_ok (c : Ctx) (hc : Hyp c) (hf : KFin c) (h64 : KT64 c) : KTail c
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
open AeadNoLeaksK10O

theorem AeadNoLeaksBoringssl.kopen_tail_ok (c : Ctx) (hc : Hyp c) (hf : KFin c) (h64 : KT64 c) : KTail c := by
  sorry
