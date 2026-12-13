-- Prove2me | Theorems.hex_67.hex_67.Thm_Q772_Poly_f_lsr32_q809l
-- name    : Q772.Poly.f_lsr32_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:41.066474+00:00
-- url     : https://prove2.me/theorems/6767deda-78ef-590a-bd9d-c546d624c6ba
-- title:
--   Q772.Poly.f_lsr32_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772.Poly`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem f_lsr32_q809l (V : Vw) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
--       sem (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 32 63) V = setR V d (V.r n >>> 32)
--   ```
--
--   **Definitions.** The statement is written with `Q772.Poly.Vw`, `Q772.Poly.sem` and `Q772.Poly.setR` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proof of `Q772.Poly.finTail_q809l` of this split imports it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

theorem f_lsr32_q809l (V : Vw) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    sem (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 32 63) V = setR V d (V.r n >>> 32) := by
  sorry

end Q772.Poly
end
