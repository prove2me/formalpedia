-- Prove2me | Theorems.hex_9c.hex_76.Thm_Q794N_dec_mi_q809l
-- name    : Q794N.dec_mi_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:26.978627+00:00
-- url     : https://prove2.me/theorems/9c76583c-e8a2-5b88-90aa-9bfa4125207f
-- title:
--   Q794N.dec_mi_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q794N`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN`):
--
--   ```lean
--   theorem dec_mi_q809l (o : Nat) (l : List MI)
--       (h : (List.range l.length).map (fun n => decode (word (o + 4 * n))) = l.map (fun x => some x.instr)) :
--       ∀ n (hn : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr
--   ```
--
--   **Definitions.** The statement is written with `Q772.word`, `Q794N.MI` and `Q794N.MI.instr` (definitions bundle `Q809L000` of this split).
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

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

theorem dec_mi_q809l (o : Nat) (l : List MI)
    (h : (List.range l.length).map (fun n => decode (word (o + 4 * n))) = l.map (fun x => some x.instr)) :
    ∀ n (hn : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr := by
  sorry

end Q794N
end
