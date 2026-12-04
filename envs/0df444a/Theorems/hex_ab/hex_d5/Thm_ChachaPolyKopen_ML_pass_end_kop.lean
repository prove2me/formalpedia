-- Prove2me | Theorems.hex_ab.hex_d5.Thm_ChachaPolyKopen_ML_pass_end_kop
-- name    : ChachaPolyKopen.ML.pass_end_kop
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T12:44:45.724718+00:00
-- url     : https://prove2.me/theorems/abd51687-4f5b-5663-9f81-6185f1c241ea
-- title:
--   ChachaPolyKopen.ML.pass_end_kop (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open`, carved for this platform from the Lean development *Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2* by the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize). The statement and its proof are that development's. It formalizes the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ChachaPolyKopen.ML`, with `open Arm64 Arm64.Obj ChachaPolyFw ChachaPolyBoringssl Poly1305Boringssl ChachaPolyKern KM`):
--
--   ```lean
--   theorem pass_end_kop (c : Ctx) (hc : Hyp c) (h64 : KT64 c) {k H : Nat} (hk : k % 320 = 0)
--       (hge : 192 ≤ c.n - k) (hkn : k ≤ c.n) (hH : H = min ((c.n - k) / 16) 20)
--       (ih : ∀ s', MainInv c (k + 320) false s' → Reach c.cpu c.p s' c.Q)
--       (s : State) (hx : XInv c k H s) : Reach c.cpu c.p s c.Q
--   ```
--
--   **Definitions.** The statement is written with `ChachaPolyFw.Reach`, `ChachaPolyKopen.Ctx`, `ChachaPolyKopen.Hyp`, `ChachaPolyKopen.KT64`, `ChachaPolyKopen.MainInv`, `ChachaPolyKopen.Ctx.Q`, `ChachaPolyKopen.Ctx.n`, `ChachaPolyKopen.Ctx.p` and `ChachaPolyKopen.ML.XInv` (definitions bundle `Kop000` of this split).
--
--   **Used by.** The proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open` of this split imports it.
-- source:
--   the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize), Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2; after the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_9c.hex_b9.Def_Kop000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace ChachaPolyKopen.ML

open Arm64 Arm64.Obj ChachaPolyFw ChachaPolyBoringssl Poly1305Boringssl ChachaPolyKern KM

theorem pass_end_kop (c : Ctx) (hc : Hyp c) (h64 : KT64 c) {k H : Nat} (hk : k % 320 = 0)
    (hge : 192 ≤ c.n - k) (hkn : k ≤ c.n) (hH : H = min ((c.n - k) / 16) 20)
    (ih : ∀ s', MainInv c (k + 320) false s' → Reach c.cpu c.p s' c.Q)
    (s : State) (hx : XInv c k H s) : Reach c.cpu c.p s c.Q := by
  sorry

end ChachaPolyKopen.ML
end
