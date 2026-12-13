-- Prove2me | Theorems.hex_60.hex_74.Thm_Q772_Poly_s_add32_q809l
-- name    : Q772.Poly.s_add32_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:36:09.878419+00:00
-- url     : https://prove2.me/theorems/60743988-58a3-55e4-b455-95484982f9b1
-- title:
--   Q772.Poly.s_add32_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772.Poly`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem s_add32_q809l (V : Vw) (d n m : BitVec 5) (a : Nat) (hd : (d == 31#5) = false)
--       (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
--       sem (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL a) V
--         = setR V d (zx (lo32 (V.r n) + lo32 (V.r m) <<< (a % 32)))
--   ```
--
--   **Definitions.** The statement is written with `Q772.Poly.Vw`, `Q772.Poly.lo32`, `Q772.Poly.sem`, `Q772.Poly.setR` and `Q772.Poly.zx` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.exists_polyOk`, `Q772.Poly.finTail_q809l`, `Q772.Poly.finish_ct_q809l` and `Q772.Poly.mulSeg_q809l` of this split import it.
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

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem s_add32_q809l (V : Vw) (d n m : BitVec 5) (a : Nat) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    sem (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL a) V
      = setR V d (zx (lo32 (V.r n) + lo32 (V.r m) <<< (a % 32))) := by
  sorry

end Q772.Poly
end
