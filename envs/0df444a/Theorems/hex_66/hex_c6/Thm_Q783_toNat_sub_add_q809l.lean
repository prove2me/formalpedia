-- Prove2me | Theorems.hex_66.hex_c6.Thm_Q783_toNat_sub_add_q809l
-- name    : Q783.toNat_sub_add_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:53.508369+00:00
-- url     : https://prove2.me/theorems/66c6d279-f0fa-56dd-9c24-910dbca6e63d
-- title:
--   Q783.toNat_sub_add_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q783`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl`):
--
--   ```lean
--   theorem toNat_sub_add_q809l (x : BitVec 64) (c i : Nat) (hc : c ≤ x.toNat) (hi : i ≤ c) :
--       (x - BitVec.ofNat 64 c + BitVec.ofNat 64 i).toNat = x.toNat - c + i
--   ```
--
--   **Used by.** The proofs of `Q783.apart_sp_q809l`, `Q783.c7_ok_q809l`, `Q783.frame_stack_q809l`, `Q783.off_sp_q809l` and `Q783.pro_ok_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q783

variable (p : PlainArgs ChArgs) (sp0 : BitVec 64)

theorem toNat_sub_add_q809l (x : BitVec 64) (c i : Nat) (hc : c ≤ x.toNat) (hi : i ≤ c) :
    (x - BitVec.ofNat 64 c + BitVec.ofNat 64 i).toNat = x.toNat - c + i := by
  sorry

end Q783
end
