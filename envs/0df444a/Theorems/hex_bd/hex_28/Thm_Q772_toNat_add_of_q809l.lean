-- Prove2me | Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
-- name    : Q772.toNat_add_of_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:17.089871+00:00
-- url     : https://prove2.me/theorems/bd28120b-6614-58b1-9b1b-7f78b47ff6a9
-- title:
--   Q772.toNat_add_of_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem toNat_add_of_q809l (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
--       (x + BitVec.ofNat 64 i).toNat = x.toNat + i
--   ```
--
--   **Used by.** The proofs of `ChachaPolyCt.chachaOk`, `ChachaPolyCt.exists_polyOk`, `Q772.Poly.finTail_q809l`, `Q772.Poly.finish_ct_q809l`, `Q772.Poly.inR_inv_q809l`, `Q772.Poly.inR_q809l`, `Q772.inbuf_off_q809l`, `Q783.ChN.loop_q809l`, `Q783.ChN.tail_q809l`, `Q783.c7_ok_q809l`, `Q794N.RaOutN.seg_q809l`, `Q794N.epi5_q809l`, `Q794N.exit512_q809l`, `Q794N.grw_q809l`, `Q794N.gw128_q809l`, `Q794N.inp_ns_q809l`, `Q794N.lb_rd64_q809l`, `Q794N.loop256_q809l`, `Q794N.mid512_q809l`, `Q794N.out_ns_q809l`, `Q794N.path512_q809l`, `Q794N.rd_d8_q809l` and `Q794N.setup512_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section

open Arm64 ChachaPolyCt

namespace Q772

theorem toNat_add_of_q809l (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  sorry

end Q772
end
