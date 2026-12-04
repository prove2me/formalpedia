-- Prove2me | Theorems.hex_73.hex_7e.Thm_ChachaPolyKseal_ML_pass_end_ksl
-- name    : ChachaPolyKseal.ML.pass_end_ksl
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T12:21:12.447432+00:00
-- url     : https://prove2.me/theorems/737e5c14-2fde-52df-8629-730d9affff56
-- title:
--   ChachaPolyKseal.ML.pass_end_ksl (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal`, carved for this platform from the Lean development *Machine-code proof of chacha20_poly1305_seal (BoringSSL AArch64 assembly seal kernel, 1120 instructions) against kernelSealSpec 80 on semantics v2* by the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 kernel: entry, 128-byte path, 5-block set-up, main loop, 64/16-byte tails, last partial block with extra ciphertext, extra-ciphertext hash, finalize). The statement and its proof are that development's. It formalizes the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ChachaPolyKseal.ML`, with `open Arm64 Arm64.Obj ChachaPolyFw ChachaPolyBoringssl Poly1305Boringssl ChachaPolyKern`):
--
--   ```lean
--   theorem pass_end_ksl (c : Ctx) (hc : Hyp c) (ht : KTail c) {k : Nat} (hk64 : k % 64 = 0) (hkl : k < c.n) (hk256 : 256 ≤ k)
--       (ih : k + 320 < c.n → ∀ s', MainInv c (k + 320) false s' → Reach c.cpu c.p s' c.Q)
--       (s : State) (hx : XInv c k s) : Reach c.cpu c.p s c.Q
--   ```
--
--   **Definitions.** The statement is written with `ChachaPolyFw.Reach`, `ChachaPolyKseal.Ctx`, `ChachaPolyKseal.Hyp`, `ChachaPolyKseal.KTail`, `ChachaPolyKseal.MainInv`, `ChachaPolyKseal.Ctx.Q`, `ChachaPolyKseal.Ctx.n`, `ChachaPolyKseal.Ctx.p` and `ChachaPolyKseal.ML.XInv` (definitions bundle `Ksl000` of this split).
--
--   **Used by.** The proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal` of this split imports it.
-- source:
--   the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 kernel: entry, 128-byte path, 5-block set-up, main loop, 64/16-byte tails, last partial block with extra ciphertext, extra-ciphertext hash, finalize), Machine-code proof of chacha20_poly1305_seal (BoringSSL AArch64 assembly seal kernel, 1120 instructions) against kernelSealSpec 80 on semantics v2; after the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_d7.hex_ac.Def_Ksl000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace ChachaPolyKseal.ML

open Arm64 Arm64.Obj ChachaPolyFw ChachaPolyBoringssl Poly1305Boringssl ChachaPolyKern

theorem pass_end_ksl (c : Ctx) (hc : Hyp c) (ht : KTail c) {k : Nat} (hk64 : k % 64 = 0) (hkl : k < c.n) (hk256 : 256 ≤ k)
    (ih : k + 320 < c.n → ∀ s', MainInv c (k + 320) false s' → Reach c.cpu c.p s' c.Q)
    (s : State) (hx : XInv c k s) : Reach c.cpu c.p s c.Q := by
  sorry

end ChachaPolyKseal.ML
end
