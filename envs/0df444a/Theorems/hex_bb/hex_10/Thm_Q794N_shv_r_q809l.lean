-- Prove2me | Theorems.hex_bb.hex_10.Thm_Q794N_shv_r_q809l
-- name    : Q794N.shv_r_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:39.297988+00:00
-- url     : https://prove2.me/theorems/bb10ecbc-3904-59dc-9949-6aa09073ad23
-- title:
--   Q794N.shv_r_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q794N`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN`):
--
--   ```lean
--   theorem shv_r_q809l (out inp : BitVec 64) (V : Vw) (j : Nat) (m : Memory) :
--       (shv out inp V j m).r 0#5 = out + BitVec.ofNat 64 (64 * j) ∧
--       (shv out inp V j m).r 1#5 = inp + BitVec.ofNat 64 (64 * j) ∧
--       (shv out inp V j m).r 29#5 = V.r 29#5 ∧ (shv out inp V j m).r 31#5 = V.r 31#5
--   ```
--
--   **Definitions.** The statement is written with `Q794N.shv` and `Q772.Poly.Vw` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `Q794N.exit512_q809l`, `Q794N.loop256_q809l` and `Q794N.sh_of_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem shv_r_q809l (out inp : BitVec 64) (V : Vw) (j : Nat) (m : Memory) :
    (shv out inp V j m).r 0#5 = out + BitVec.ofNat 64 (64 * j) ∧
    (shv out inp V j m).r 1#5 = inp + BitVec.ofNat 64 (64 * j) ∧
    (shv out inp V j m).r 29#5 = V.r 29#5 ∧ (shv out inp V j m).r 31#5 = V.r 31#5 := by
  sorry

end

end Q794N
end
