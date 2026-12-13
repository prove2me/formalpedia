-- Prove2me | Theorems.hex_a6.hex_f4.Thm_Q794N_rd_d8_q809l
-- name    : Q794N.rd_d8_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:55.00423+00:00
-- url     : https://prove2.me/theorems/a6f442ed-fb9e-5b8c-9aca-ca1e840d6242
-- title:
--   Q794N.rd_d8_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q794N`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl`):
--
--   ```lean
--   theorem rd_d8_q809l (m : Memory) {F : BitVec 64} (fs : F.toNat + 64 ≤ 2 ^ 64) (u : Nat → BitVec 64) (q : Nat)
--       (hq : q < 8) :
--       ((((((((m.write64 (F + BitVec.ofNat 64 0) (u 0)).write64 (F + BitVec.ofNat 64 0 + 8#64) (u 1)).write64
--         (F + BitVec.ofNat 64 16) (u 2)).write64 (F + BitVec.ofNat 64 16 + 8#64) (u 3)).write64
--         (F + BitVec.ofNat 64 32) (u 4)).write64 (F + BitVec.ofNat 64 32 + 8#64) (u 5)).write64
--         (F + BitVec.ofNat 64 48) (u 6)).write64 (F + BitVec.ofNat 64 48 + 8#64) (u 7)).read64
--         (F + BitVec.ofNat 64 (8 * q)) = u q
--   ```
--
--   **Used by.** The proof of `Q794N.setup512_q809l` of this split imports it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439

section

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

theorem rd_d8_q809l (m : Memory) {F : BitVec 64} (fs : F.toNat + 64 ≤ 2 ^ 64) (u : Nat → BitVec 64) (q : Nat)
    (hq : q < 8) :
    ((((((((m.write64 (F + BitVec.ofNat 64 0) (u 0)).write64 (F + BitVec.ofNat 64 0 + 8#64) (u 1)).write64
      (F + BitVec.ofNat 64 16) (u 2)).write64 (F + BitVec.ofNat 64 16 + 8#64) (u 3)).write64
      (F + BitVec.ofNat 64 32) (u 4)).write64 (F + BitVec.ofNat 64 32 + 8#64) (u 5)).write64
      (F + BitVec.ofNat 64 48) (u 6)).write64 (F + BitVec.ofNat 64 48 + 8#64) (u 7)).read64
      (F + BitVec.ofNat 64 (8 * q)) = u q := by
  sorry

end Q794N
end
