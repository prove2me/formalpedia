-- Prove2me | Theorems.hex_64.hex_81.Thm_Q783_pro_ok_q809l
-- name    : Q783.pro_ok_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:52.217665+00:00
-- url     : https://prove2.me/theorems/64812701-8c1b-59ac-a9ef-5c332805714d
-- title:
--   Q783.pro_ok_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q783`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772`):
--
--   ```lean
--   theorem pro_ok_q809l {ra : BitVec 64}
--       (hN : CalleeOk k ctr32NohwAddr (fun n => 0 < n))
--       (hV : CalleeOk k ctr32NeonAddr (fun n => 192 ≤ n)) (hE : Ctx p sp0 E ra) :
--       Reach2 k E E (Qfin p E)
--   ```
--
--   **Definitions.** The statement is written with `Q783.CalleeOk`, `Q783.Ctx`, `Q783.Qfin` and `Q783.Reach2` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proof of `ChachaPolyCt.chachaOk` of this split imports it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

set_option maxHeartbeats 30000000 in
theorem pro_ok_q809l {ra : BitVec 64}
    (hN : CalleeOk k ctr32NohwAddr (fun n => 0 < n))
    (hV : CalleeOk k ctr32NeonAddr (fun n => 192 ≤ n)) (hE : Ctx p sp0 E ra) :
    Reach2 k E E (Qfin p E) := by
  sorry

end Q783
end
