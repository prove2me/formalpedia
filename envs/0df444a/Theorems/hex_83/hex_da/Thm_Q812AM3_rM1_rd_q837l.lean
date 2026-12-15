-- Prove2me | Theorems.hex_83.hex_da.Thm_Q812AM3_rM1_rd_q837l
-- name    : Q812AM3.rM1_rd_q837l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:17.85653+00:00
-- url     : https://prove2.me/theorems/83dae390-0cae-5f37-943d-5b6e6eceac0e
-- title:
--   Q812AM3.rM1_rd_q837l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocMetaOk_v4` and `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, carved for this platform from the Lean development *Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812AM3`, with `open Arm64 ChachaPolyCt Mng Q812Fr2`, `open Q812C (TR upd fsub64 fsub32)`, `open Q812L2`):
--
--   ```lean
--   theorem rM1_rd_q837l (m : Memory) (v : BitVec 5 → BitVec 64) (B : BitVec 64) :
--       (rM1 m v B).read64 (B + 0x20#64) = v 21#5 ∧ (rM1 m v B).read64 (B + 0x20#64 + 8#64) = v 22#5 ∧
--       (rM1 m v B).read64 (B + 0x30#64) = v 23#5 ∧ (rM1 m v B).read64 (B + 0x30#64 + 8#64) = v 24#5 ∧
--       (rM1 m v B).read64 B = m.read64 B ∧ (rM1 m v B).read64 (B + 8#64) = m.read64 (B + 8#64) ∧
--       (rM1 m v B).read64 (B + 0x10#64) = m.read64 (B + 0x10#64) ∧
--       (rM1 m v B).read64 (B + 0x10#64 + 8#64) = m.read64 (B + 0x10#64 + 8#64)
--   ```
--
--   **Definitions.** The statement is written with `Q812AM3.rM1` (definitions bundle `Q837L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.ml2_allocMetaOk_v4`, `Q812AM3.b1OkX_q837l`, `Q812AM3.b1Ok_q837l`, `Q812AM3.b2OkX_q837l`, `Q812AM3.mTailX_q837l`, `Q812AM3.mTail_q837l`, `Q812AM3.slowK_of_q837l`, `Q812AM3.slowMX_q837l` and `Q812AM3.slowM_q837l` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000

section

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

theorem rM1_rd_q837l (m : Memory) (v : BitVec 5 → BitVec 64) (B : BitVec 64) :
    (rM1 m v B).read64 (B + 0x20#64) = v 21#5 ∧ (rM1 m v B).read64 (B + 0x20#64 + 8#64) = v 22#5 ∧
    (rM1 m v B).read64 (B + 0x30#64) = v 23#5 ∧ (rM1 m v B).read64 (B + 0x30#64 + 8#64) = v 24#5 ∧
    (rM1 m v B).read64 B = m.read64 B ∧ (rM1 m v B).read64 (B + 8#64) = m.read64 (B + 8#64) ∧
    (rM1 m v B).read64 (B + 0x10#64) = m.read64 (B + 0x10#64) ∧
    (rM1 m v B).read64 (B + 0x10#64 + 8#64) = m.read64 (B + 0x10#64 + 8#64) := by
  sorry

end Q812AM3
end
