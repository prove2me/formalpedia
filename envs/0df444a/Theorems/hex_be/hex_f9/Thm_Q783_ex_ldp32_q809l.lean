-- Prove2me | Theorems.hex_be.hex_f9.Thm_Q783_ex_ldp32_q809l
-- name    : Q783.ex_ldp32_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:50.677972+00:00
-- url     : https://prove2.me/theorems/bef98ab0-c755-52e9-9640-34b8c3da412f
-- title:
--   Q783.ex_ldp32_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q783`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772`):
--
--   ```lean
--   theorem ex_ldp32_q809l (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64)
--       (ps : PState) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
--       (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) (hn : (n == 31#5) = false)
--       (hea : R.read n + off = ea)
--       (hr1 : M.canRead ea 4 = true) (hr2 : M.canRead (ea + 4#64) 4 = true) :
--       execInstPure (.ldp .W32 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off)) (st e R V M pc ps)
--         = st e ((R.write d1 (ldVal .W32 (M.readSized .W32 false ea))).write d2
--             (ldVal .W32 (M.readSized .W32 false (ea + 4#64)))) V M (pc + 4#64) ps
--   ```
--
--   **Definitions.** The statement is written with `Q772.ldVal` and `Q772.st` (definitions bundle `Q809L000` of this split).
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

theorem ex_ldp32_q809l (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64)
    (ps : PState) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : R.read n + off = ea)
    (hr1 : M.canRead ea 4 = true) (hr2 : M.canRead (ea + 4#64) 4 = true) :
    execInstPure (.ldp .W32 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off)) (st e R V M pc ps)
      = st e ((R.write d1 (ldVal .W32 (M.readSized .W32 false ea))).write d2
          (ldVal .W32 (M.readSized .W32 false (ea + 4#64)))) V M (pc + 4#64) ps := by
  sorry

end Q783
end
