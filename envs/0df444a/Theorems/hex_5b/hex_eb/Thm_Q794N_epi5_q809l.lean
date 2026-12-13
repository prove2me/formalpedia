-- Prove2me | Theorems.hex_5b.hex_eb.Thm_Q794N_epi5_q809l
-- name    : Q794N.epi5_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:27.12406+00:00
-- url     : https://prove2.me/theorems/5bebed3f-c05b-5ef3-8bb5-9749c1b25e46
-- title:
--   Q794N.epi5_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q794N`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN`):
--
--   ```lean
--   theorem epi5_q809l (X : Cx E F lo out inp n) (raN : RaOutN E)
--       (V : Bool → Vw) (hF : ∀ b, Frm (E b) F lo out n ⟨(V b).r, F, (V b).ps, (V b).m, (V b).v⟩)
--       (hsp : ∀ b, (V b).sp = F - 128#64) (P : Bool → Memory → Prop)
--       (hP : ∀ b, P b (V b).m) :
--       Reach k E (fun b => mk (E b) (V b) 0x100ab38#64)
--         (fun T => ∀ b, Ret (Ar F lo out n) (E b) (T b) ∧ P b (T b).mem)
--   ```
--
--   **Definitions.** The statement is written with `Q772.Reach`, `Q794N.RaOutN`, `Q772.Poly.Ret`, `Q772.Poly.Vw`, `Q772.Poly.mk`, `Q783.ChN.Ar`, `Q783.ChN.Cx` and `Q783.ChN.Frm` (definitions bundle `Q809L000` of this split).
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
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem epi5_q809l (X : Cx E F lo out inp n) (raN : RaOutN E)
    (V : Bool → Vw) (hF : ∀ b, Frm (E b) F lo out n ⟨(V b).r, F, (V b).ps, (V b).m, (V b).v⟩)
    (hsp : ∀ b, (V b).sp = F - 128#64) (P : Bool → Memory → Prop)
    (hP : ∀ b, P b (V b).m) :
    Reach k E (fun b => mk (E b) (V b) 0x100ab38#64)
      (fun T => ∀ b, Ret (Ar F lo out n) (E b) (T b) ∧ P b (T b).mem) := by
  sorry

end

end Q794N
end
