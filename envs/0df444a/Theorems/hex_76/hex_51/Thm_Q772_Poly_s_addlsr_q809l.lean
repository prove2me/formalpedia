-- Prove2me | Theorems.hex_76.hex_51.Thm_Q772_Poly_s_addlsr_q809l
-- name    : Q772.Poly.s_addlsr_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:36:10.187803+00:00
-- url     : https://prove2.me/theorems/76510a72-5d54-5780-b328-807f547a54ef
-- title:
--   Q772.Poly.s_addlsr_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772.Poly`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem s_addlsr_q809l (V : Vw) (d n m : BitVec 5) (a : Nat) (ha : a < 64) (hd : (d == 31#5) = false)
--       (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
--       sem (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSR a) V
--         = setR V d (V.r n + V.r m >>> a)
--   ```
--
--   **Definitions.** The statement is written with `Q772.Poly.Vw`, `Q772.Poly.sem` and `Q772.Poly.setR` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `Q772.Poly.finTail_q809l` and `Q772.Poly.mulSeg_q809l` of this split import it.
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

theorem s_addlsr_q809l (V : Vw) (d n m : BitVec 5) (a : Nat) (ha : a < 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    sem (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSR a) V
      = setR V d (V.r n + V.r m >>> a) := by
  sorry

end Q772.Poly
end
