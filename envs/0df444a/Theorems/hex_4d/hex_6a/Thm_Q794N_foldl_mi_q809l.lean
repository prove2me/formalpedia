-- Prove2me | Theorems.hex_4d.hex_6a.Thm_Q794N_foldl_mi_q809l
-- name    : Q794N.foldl_mi_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:27.182637+00:00
-- url     : https://prove2.me/theorems/4d6a29f9-0655-5d63-9ef9-6a57b4d4a186
-- title:
--   Q794N.foldl_mi_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q794N`, with `open Arm64 ChachaPolyCt Q772 Q772.Poly Q783.ChN`):
--
--   ```lean
--   theorem foldl_mi_q809l (l : List MI) (V : Vw) :
--       l.foldl (fun V x => x.f V) V = ⟨((MI.sops l).foldl (fun V op => op.f V) V).r, V.sp, V.ps, V.m,
--         vrun (MI.vops l) V.v⟩
--   ```
--
--   **Definitions.** The statement is written with `Q794N.MI`, `Q794N.vrun`, `Q772.Poly.Vw`, `Q783.ChN.Op`, `Q794N.MI.f`, `Q794N.MI.sops`, `Q794N.MI.vops` and `Q783.ChN.Op.f` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.chachaOk`, `Q794N.exit512_q809l`, `Q794N.loop256_q809l`, `Q794N.path512_q809l` and `Q794N.setup512_q809l` of this split import it.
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

open Arm64 ChachaPolyCt Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem foldl_mi_q809l (l : List MI) (V : Vw) :
    l.foldl (fun V x => x.f V) V = ⟨((MI.sops l).foldl (fun V op => op.f V) V).r, V.sp, V.ps, V.m,
      vrun (MI.vops l) V.v⟩ := by
  sorry

end Q794N
end
