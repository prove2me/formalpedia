-- Prove2me | Theorems.hex_a3.hex_fe.Thm_Q783_off_sp_q809l
-- name    : Q783.off_sp_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:51.510889+00:00
-- url     : https://prove2.me/theorems/a3fe2c6a-5547-5bc7-a7fb-6a88d8e88d51
-- title:
--   Q783.off_sp_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q783`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772`):
--
--   ```lean
--   theorem off_sp_q809l {x : BitVec 64} (c1 j c2 n : Nat) (hx : 0x70 ≤ x.toNat) (hj : j ≤ c1)
--       (hc1 : c1 ≤ 0x70) (hc2 : c2 ≤ 0x70) (hn : n ≤ c2) (hd : c2 < c1 - j ∨ c1 - j + n ≤ c2) :
--       Off (x - BitVec.ofNat 64 c1 + BitVec.ofNat 64 j) (x - BitVec.ofNat 64 c2) n
--   ```
--
--   **Definitions.** The statement is written with `Q772.Off` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proof of `Q783.pro_ok_q809l` of this split imports it.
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

theorem off_sp_q809l {x : BitVec 64} (c1 j c2 n : Nat) (hx : 0x70 ≤ x.toNat) (hj : j ≤ c1)
    (hc1 : c1 ≤ 0x70) (hc2 : c2 ≤ 0x70) (hn : n ≤ c2) (hd : c2 < c1 - j ∨ c1 - j + n ≤ c2) :
    Off (x - BitVec.ofNat 64 c1 + BitVec.ofNat 64 j) (x - BitVec.ofNat 64 c2) n := by
  sorry

end Q783
end
