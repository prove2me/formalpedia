-- Prove2me | Theorems.hex_cb.hex_af.Thm_Q783_ras_out_q809l
-- name    : Q783.ras_out_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:17.915382+00:00
-- url     : https://prove2.me/theorems/cbafa412-dcad-5fa7-818c-cbc50676ba2a
-- title:
--   Q783.ras_out_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q783`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl`):
--
--   ```lean
--   theorem ras_out_q809l : ∀ x ∈ returnSites chacha20Addr, x.toNat < 0x1004c0c ∨ 0x1004d34 ≤ x.toNat
--   ```
--
--   **Used by.** The proofs of `Q783.c7_ok_q809l` and `Q783.pro_ok_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem ras_out_q809l : ∀ x ∈ returnSites chacha20Addr, x.toNat < 0x1004c0c ∨ 0x1004d34 ≤ x.toNat := by
  sorry

end Q783
end
