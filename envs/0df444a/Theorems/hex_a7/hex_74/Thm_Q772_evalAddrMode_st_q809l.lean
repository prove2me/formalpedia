-- Prove2me | Theorems.hex_a7.hex_74.Thm_Q772_evalAddrMode_st_q809l
-- name    : Q772.evalAddrMode_st_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:36:45.431451+00:00
-- url     : https://prove2.me/theorems/a77449d5-4e2a-556c-83d5-a3227edb9bec
-- title:
--   Q772.evalAddrMode_st_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem evalAddrMode_st_q809l (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64)
--       (ps : PState) (n : BitVec 5) (hn : (n == 31#5) = false) :
--       (st e R V M pc ps).readReg64 (.gpr n) = R.read n
--   ```
--
--   **Definitions.** The statement is written with `Q772.st` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `Q772.am_off_q809l`, `Q772.am_un_q809l`, `Q772.x_mov_q809l`, `Q772.x_tst_q809l`, `Q783.c7_ok_q809l` and `Q783.pro_ok_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

variable {R R' : Bool → RegFile} {V V' : Bool → VRegFile} {M M' : Bool → Memory}
  {pc pc' : BitVec 64} {ps ps' : Bool → PState}

theorem evalAddrMode_st_q809l (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64)
    (ps : PState) (n : BitVec 5) (hn : (n == 31#5) = false) :
    (st e R V M pc ps).readReg64 (.gpr n) = R.read n := by
  sorry

end Q772
end
