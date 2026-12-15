-- Prove2me | Theorems.hex_b0.hex_86.Thm_Q812CF4_sSt_q837l
-- name    : Q812CF4.sSt_q837l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:52.838364+00:00
-- url     : https://prove2.me/theorems/b0861332-6f48-5e57-b0bc-202a5c5db212
-- title:
--   Q812CF4.sSt_q837l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocMetaOk_v4` and `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, carved for this platform from the Lean development *Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812CF4`, with `open Arm64 ChachaPolyCt`, `open Q812CF`, `open Q812C (TR upd fsub32)`, `open Q812L2`):
--
--   ```lean
--   theorem sSt_q837l (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
--       (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (sz : MemWidth) (rt : Reg)
--       (addr : AddrMode) (ea : BitVec 64) (x : Bool → BitVec 64)
--       (hdec : decode (Q772.word o) = some (.str sz rt addr))
--       (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
--       (hw : ∀ b, Q772.RwN (m b) ea sz.bytes)
--       (hv : ∀ b, (S b).readReg64 rt = x b)
--       (hcode : ∀ b, Q772.Code ((m b).writeSized sz ea (x b)))
--       (h : ∀ T : Bool → State,
--         (∀ b, SV (E b) (T b) (X + 4#64) SP ((m b).writeSized sz ea (x b)) (v b) (ps b) (O b)) →
--           TR k s T Q)
--       (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
--       (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
--       (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
--       (hpv : ¬ InMain X := by unfold InMain; decide) :
--       TR k s S Q
--   ```
--
--   **Definitions.** The statement is written with `Q772.Code`, `Q772.RwN`, `Q772.word`, `Q812C.TR` and `Q812L2.SV` (definitions bundle `Q837L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.ml2_allocMetaOk_v4`, `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, `Q812AM3.b1OkX_q837l`, `Q812AM3.b1Ok_q837l`, `Q812AM3.b2OkX_q837l`, `Q812AM3.mRun_q837l`, `Q812AM3.slowK_of_q837l`, `Q812AM3.slowTail_q837l`, `Q812NF.nf_of_obl_q837l` and `Q812NF.nz6_all_q837l` of this split import it.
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

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR upd fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

theorem sSt_q837l (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.str sz rt addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, Q772.RwN (m b) ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = x b)
    (hcode : ∀ b, Q772.Code ((m b).writeSized sz ea (x b)))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP ((m b).writeSized sz ea (x b)) (v b) (ps b) (O b)) →
        TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  sorry

end

end Q812CF4
end
