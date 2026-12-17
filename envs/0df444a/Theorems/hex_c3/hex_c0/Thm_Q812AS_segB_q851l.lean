-- Prove2me | Theorems.hex_c3.hex_c0.Thm_Q812AS_segB_q851l
-- name    : Q812AS.segB_q851l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T14:56:07.265688+00:00
-- url     : https://prove2.me/theorems/c3c02da7-cf61-5278-a5ce-499e899ca588
-- title:
--   Q812AS.segB_q851l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocSlotOk_v3`, carved for this platform from the Lean development *Machine-code proof of musl mallocng's alloc_slot contract (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statement ChachaPolyCt.ml2_allocSlotOk_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812AS`, with `open Arm64 ChachaPolyCt Mng Q812Fr2`, `open Q812L2`, `open Q812C (TR upd)`):
--
--   ```lean
--   theorem segB_q851l {S : Bool → State} {ps : Bool → Option PState} {base mA a1 c2 x28 : BitVec 64} {sc : Nat}
--       {u : Bool → BitVec 64} {hb : Bool → BitVec 8} {H : Bool → BitVec 16}
--       (hS : ∀ b, SV (E b) (S b) 0x100c2c8#64 SP (m b) (v b) (ps b) (O b))
--       (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
--       (e0 : ∀ b, v b 0#5 = base) (e1 : ∀ b, v b 1#5 = a1) (e2 : ∀ b, v b 2#5 = c2)
--       (e19 : ∀ b, v b 19#5 = mA) (e21 : ∀ b, v b 21#5 = BitVec.ofNat 64 sc)
--       (e22 : ∀ b, v b 22#5 = 0x1011000#64) (e23 : ∀ b, v b 23#5 = BitVec.ofNat 64 sc)
--       (e28 : ∀ b, v b 28#5 = x28) (hsc : sc < 48)
--       (hA : mA.toNat + 64 < 2 ^ 64) (hBs : base.toNat + 16 < 2 ^ 64)
--       (dMB : mA.toNat + 40 ≤ base.toNat ∨ base.toNat + 16 ≤ mA.toNat)
--       (dMC : mA.toNat + 40 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ mA.toNat)
--       (dBC : base.toNat + 16 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ base.toNat)
--       (hrA : ∀ b i, i < 40 → IsRw (m b) (mA + BitVec.ofNat 64 i))
--       (hrB : ∀ b i, i < 16 → IsRw (m b) (base + BitVec.ofNat 64 i))
--       (hu : ∀ b, U64At (m b) (uAd sc) (u b))
--       (hnx : ∀ b, U64At (m b) (mA + 8#64) 0#64)
--       (hhb : ∀ b, (m b).read8 (base + 8#64) = hb b)
--       (hH : ∀ b, BytesAt (m b) (mA + 0x20#64) (leBytes16 (H b)))
--       (h : ∀ (T : Bool → State) (pp : Bool → Option PState),
--         (∀ b, ∃ w, SV (E b) (T b) 0x100c6f0#64 SP (mB (m b) mA base sc (u b) x28 a1 c2 (hb b) (H b)) w (pp b) (O b) ∧
--           w 0#5 = sub1V (avV a1) ∧ w 22#5 = mallocCtxAddr ∧
--           ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 21#5 →
--             j ≠ 22#5 → j ≠ 28#5 → w j = v b j) →
--         TR k s T Q) :
--       TR k s S Q
--   ```
--
--   **Definitions.** The statement is written with `Q812AS.avV`, `Q812AS.mB`, `Q812AS.sub1V`, `Q812AS.uAd`, `Q812C.TR` and `Q812L2.SV` (definitions bundle `Q851L000` of this split).
--
--   **Used by.** The proof of `Q812AS.VM.VX.grpMapX_of_q851l` of this split imports it.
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
import Definitions.hex_a2.hex_13.Def_Q851L000

section

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

theorem segB_q851l {S : Bool → State} {ps : Bool → Option PState} {base mA a1 c2 x28 : BitVec 64} {sc : Nat}
    {u : Bool → BitVec 64} {hb : Bool → BitVec 8} {H : Bool → BitVec 16}
    (hS : ∀ b, SV (E b) (S b) 0x100c2c8#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (e0 : ∀ b, v b 0#5 = base) (e1 : ∀ b, v b 1#5 = a1) (e2 : ∀ b, v b 2#5 = c2)
    (e19 : ∀ b, v b 19#5 = mA) (e21 : ∀ b, v b 21#5 = BitVec.ofNat 64 sc)
    (e22 : ∀ b, v b 22#5 = 0x1011000#64) (e23 : ∀ b, v b 23#5 = BitVec.ofNat 64 sc)
    (e28 : ∀ b, v b 28#5 = x28) (hsc : sc < 48)
    (hA : mA.toNat + 64 < 2 ^ 64) (hBs : base.toNat + 16 < 2 ^ 64)
    (dMB : mA.toNat + 40 ≤ base.toNat ∨ base.toNat + 16 ≤ mA.toNat)
    (dMC : mA.toNat + 40 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ mA.toNat)
    (dBC : base.toNat + 16 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ base.toNat)
    (hrA : ∀ b i, i < 40 → IsRw (m b) (mA + BitVec.ofNat 64 i))
    (hrB : ∀ b i, i < 16 → IsRw (m b) (base + BitVec.ofNat 64 i))
    (hu : ∀ b, U64At (m b) (uAd sc) (u b))
    (hnx : ∀ b, U64At (m b) (mA + 8#64) 0#64)
    (hhb : ∀ b, (m b).read8 (base + 8#64) = hb b)
    (hH : ∀ b, BytesAt (m b) (mA + 0x20#64) (leBytes16 (H b)))
    (h : ∀ (T : Bool → State) (pp : Bool → Option PState),
      (∀ b, ∃ w, SV (E b) (T b) 0x100c6f0#64 SP (mB (m b) mA base sc (u b) x28 a1 c2 (hb b) (H b)) w (pp b) (O b) ∧
        w 0#5 = sub1V (avV a1) ∧ w 22#5 = mallocCtxAddr ∧
        ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 21#5 →
          j ≠ 22#5 → j ≠ 28#5 → w j = v b j) →
      TR k s T Q) :
    TR k s S Q := by
  sorry

end

end Q812AS
end
