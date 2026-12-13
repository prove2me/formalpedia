-- Prove2me | Theorems.hex_b0.hex_6c.Thm_Q772_x_tst_q809l
-- name    : Q772.x_tst_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:37:31.002573+00:00
-- url     : https://prove2.me/theorems/b06c013e-559b-5302-ad72-28dcbc6b92c2
-- title:
--   Q772.x_tst_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem x_tst_q809l (hn : (n == 31#5) = false) (mask : BitVec 64) :
--       execInstPure (.logicalImm .W64 .ANDS .xzr (.gpr n) mask) (st e R V M pc ps)
--         = st e R V M (pc + 4#64) (tstPS (R.read n &&& mask))
--   ```
--
--   **Definitions.** The statement is written with `Q772.st` and `Q772.tstPS` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proof of `Q783.pro_ok_q809l` of this split imports it.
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

variable {e : State} {R : RegFile} {V : VRegFile} {M : Memory} {pc : BitVec 64} {ps : PState}
  {d n m : BitVec 5}

theorem x_tst_q809l (hn : (n == 31#5) = false) (mask : BitVec 64) :
    execInstPure (.logicalImm .W64 .ANDS .xzr (.gpr n) mask) (st e R V M pc ps)
      = st e R V M (pc + 4#64) (tstPS (R.read n &&& mask)) := by
  sorry

end Q772
end
