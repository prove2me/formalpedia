-- Prove2me | Theorems.hex_7d.hex_ea.Thm_Q772_clean_read2_q809l
-- name    : Q772.clean_read2_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:36:45.266577+00:00
-- url     : https://prove2.me/theorems/7deaf211-93b4-5997-bea0-5fda43dfa60d
-- title:
--   Q772.clean_read2_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem clean_read2_q809l (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m]
--   ```
--
--   **Definitions.** The statement is written with `Q772.Clean` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.chachaOk`, `Q772.Poly.finish_ct_q809l`, `Q772.Poly.kldpPost_q809l`, `Q772.Poly.kldpW_q809l`, `Q772.Poly.kldpX_sp_q809l`, `Q783.ChN.loop_q809l`, `Q783.ChN.tail_q809l`, `Q783.c7_ok_q809l`, `Q783.pro_ok_q809l`, `Q794N.epi5_q809l`, `Q794N.kldpD_q809l`, `Q794N.loop256_q809l`, `Q794N.mid512_q809l`, `Q794N.path512_q809l` and `Q794N.setup512_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem clean_read2_q809l (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  sorry

end Q772
end
