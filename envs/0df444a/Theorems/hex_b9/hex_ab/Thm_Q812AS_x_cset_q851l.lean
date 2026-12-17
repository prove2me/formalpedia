-- Prove2me | Theorems.hex_b9.hex_ab.Thm_Q812AS_x_cset_q851l
-- name    : Q812AS.x_cset_q851l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T14:55:19.081656+00:00
-- url     : https://prove2.me/theorems/b9ab0d88-6088-5c4b-8595-5c4d43363fa3
-- title:
--   Q812AS.x_cset_q851l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocSlotOk_v3`, carved for this platform from the Lean development *Machine-code proof of musl mallocng's alloc_slot contract (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statement ChachaPolyCt.ml2_allocSlotOk_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812AS`, with `open Arm64 ChachaPolyCt Mng`):
--
--   ```lean
--   theorem x_cset_q851l (u : State) (d : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false) :
--       execInstPure (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr c) u =
--         { u with regs := u.regs.write d (if ConditionHolds c u.pstate = true then 0#64 else 1#64), pc := u.pc + 4#64 }
--   ```
--
--   **Used by.** The proof of `Q812AS.VM.VX.grpMap_of_q851l` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proof of musl mallocng's alloc_slot contract (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statement ChachaPolyCt.ml2_allocSlotOk_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_9a.hex_61.Def_ChachaPolyCt_StateInvTrim

section

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Mem.readSized

theorem x_cset_q851l (u : State) (d : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false) :
    execInstPure (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr c) u =
      { u with regs := u.regs.write d (if ConditionHolds c u.pstate = true then 0#64 else 1#64), pc := u.pc + 4#64 } := by
  sorry

end Q812AS
end
