-- Prove2me | Theorems.hex_7f.hex_4f.Thm_Q772_read32_write32_apart_q809l
-- name    : Q772.read32_write32_apart_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:36:46.145685+00:00
-- url     : https://prove2.me/theorems/7f4f8393-b9d0-5314-939d-547fef4aae8e
-- title:
--   Q772.read32_write32_apart_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem read32_write32_apart_q809l (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 4 a 4) :
--       (m.write32 a v).read32 x = m.read32 x
--   ```
--
--   **Definitions.** The statement is written with `Q772.Apart` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.exists_polyOk`, `Q772.Poly.finTail_q809l`, `Q772.Poly.finish_ct_q809l` and `Q783.pro_ok_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt

namespace Q772

theorem read32_write32_apart_q809l (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 4 a 4) :
    (m.write32 a v).read32 x = m.read32 x := by
  sorry

end Q772
end
