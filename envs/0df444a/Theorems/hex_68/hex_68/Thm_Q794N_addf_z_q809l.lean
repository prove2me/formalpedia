-- Prove2me | Theorems.hex_68.hex_68.Thm_Q794N_addf_z_q809l
-- name    : Q794N.addf_z_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:54.917919+00:00
-- url     : https://prove2.me/theorems/68680011-c503-58cb-9ae9-a9bf8690339a
-- title:
--   Q794N.addf_z_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q794N`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl`):
--
--   ```lean
--   theorem addf_z_q809l (a b : BitVec 64) : (AddWithCarry64 a b false).2.z = decide (a + b = 0#64)
--   ```
--
--   **Used by.** The proof of `Q794N.exit512_q809l` of this split imports it.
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

variable {k : State → State}

theorem addf_z_q809l (a b : BitVec 64) : (AddWithCarry64 a b false).2.z = decide (a + b = 0#64) := by
  sorry

end Q794N
end
