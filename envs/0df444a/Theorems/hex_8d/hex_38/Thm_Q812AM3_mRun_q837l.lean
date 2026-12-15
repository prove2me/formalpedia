-- Prove2me | Theorems.hex_8d.hex_38.Thm_Q812AM3_mRun_q837l
-- name    : Q812AM3.mRun_q837l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:42.877937+00:00
-- url     : https://prove2.me/theorems/8d3867d7-abe0-59ff-8493-4a888a86c70d
-- title:
--   Q812AM3.mRun_q837l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocMetaOk_v4` and `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, carved for this platform from the Lean development *Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812AM3`, with `open Arm64 ChachaPolyCt Mng Q812Fr2`, `open Q812C (TR upd fsub64 fsub32)`, `open Q812L2`, `open Q812CF4 (Ag ML )`):
--
--   ```lean
--   theorem mRun_q837l {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
--       {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
--       {ps : Bool → Option PState} {O : Bool → LinuxOsState} {sh N : Nat} (hk : KernelOk k)
--       (hS : ∀ b, SV (s b) (S b) 0x100bc70#64 B (m b) (v b) (ps b) (O b))
--       (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (hB : 0x40 ≤ B.toNat)
--       (hW : ∀ b a, Win B 0x40 a → IsRw (m b) a) (hWi : ∀ a, Win B 0x40 a → ¬ InImage a)
--       (h20 : ∀ b, v b 20#5 = 0x1011000#64) (h24 : ∀ b, v b 24#5 = 4096#64)
--       (c28 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x28#64) 8)
--       (c30 : ∀ b, U64At (m b) (mallocCtxAddr + 0x30#64) (BitVec.ofNat 64 sh))
--       (c48 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x48#64) 8)
--       (hpg : ∀ b, U64At (m b) 0x1010fa8#64 4096#64)
--       (hN : N = 2 ^ (sh + 1)) (hs : sh < 64) (hN48 : 4096 * N < 2 ^ 48)
--       (hgap : ∃ base, ValidMmapAddr (m false) base (4096 * N))
--       (hpe : ∀ a, (m false).perm a = (m true).perm a) (hve : ∀ a, (m false).vmMeta a = (m true).vmMeta a)
--       (hpo : (O false).physMemAvail = (O true).physMemAvail)
--       (hph : ∀ b, 4096 ≤ (O b).physMemAvail)
--       (H : ∀ (T : Bool → State) (Mt : Bool → Memory) (x : BitVec 64)
--           (v' : Bool → BitVec 5 → BitVec 64),
--         ValidMmapAddr (m false) x (4096 * N) →
--         (∀ b, Q772.Wrote (fun a => Win B 0x40 a ∨ CtxW a)
--           ((mzM (m b) x (4096 * N)).setPermNonFrozen (x + 4096#64) 4096 Perm.rw) (Mt b)) →
--         (∀ b, U64At (Mt b) (mallocCtxAddr + 0x28#64) (BitVec.ofNat 64 (N - 1))) →
--         (∀ b, U64At (Mt b) (mallocCtxAddr + 0x30#64) (BitVec.ofNat 64 (sh + 1))) →
--         (∀ b, U64At (Mt b) (mallocCtxAddr + 0x48#64) (x + 4096#64)) →
--         (∀ b (j : BitVec 5), 25 ≤ j.toNat → j ≠ 30#5 → v' b j = v b j) →
--         (∀ b, v' b 20#5 = 0x1011000#64) → (∀ b, v' b 21#5 = x + 4096#64) →
--         (∀ b, SV (s b) (T b) 0x100bdcc#64 B (Mt b) (v' b) none (mpOs (O b))) → TR k s T Q) :
--       TR k s S Q
--   ```
--
--   **Definitions.** The statement is written with `Q772.RwN`, `Q772.Wrote`, `Q812AM3.CtxW`, `Q812AM3.mpOs`, `Q812AM3.mzM`, `Q812C.TR`, `Q812L2.SV` and `Q812L2.Win` (definitions bundle `Q837L000` of this split).
--
--   **Used by.** The proofs of `Q812AM3.mTailX_q837l`, `Q812AM3.mTail_q837l`, `Q812AM3.slowMX_q837l` and `Q812AM3.slowM_q837l` of this split import it.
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
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {s : Bool → State}

theorem mRun_q837l {k : State → State} {Q : (Bool → State) → Prop} {S : Bool → State}
    {B : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState} {sh N : Nat} (hk : KernelOk k)
    (hS : ∀ b, SV (s b) (S b) 0x100bc70#64 B (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hal : B.toNat % 16 = 0) (hB : 0x40 ≤ B.toNat)
    (hW : ∀ b a, Win B 0x40 a → IsRw (m b) a) (hWi : ∀ a, Win B 0x40 a → ¬ InImage a)
    (h20 : ∀ b, v b 20#5 = 0x1011000#64) (h24 : ∀ b, v b 24#5 = 4096#64)
    (c28 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x28#64) 8)
    (c30 : ∀ b, U64At (m b) (mallocCtxAddr + 0x30#64) (BitVec.ofNat 64 sh))
    (c48 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x48#64) 8)
    (hpg : ∀ b, U64At (m b) 0x1010fa8#64 4096#64)
    (hN : N = 2 ^ (sh + 1)) (hs : sh < 64) (hN48 : 4096 * N < 2 ^ 48)
    (hgap : ∃ base, ValidMmapAddr (m false) base (4096 * N))
    (hpe : ∀ a, (m false).perm a = (m true).perm a) (hve : ∀ a, (m false).vmMeta a = (m true).vmMeta a)
    (hpo : (O false).physMemAvail = (O true).physMemAvail)
    (hph : ∀ b, 4096 ≤ (O b).physMemAvail)
    (H : ∀ (T : Bool → State) (Mt : Bool → Memory) (x : BitVec 64)
        (v' : Bool → BitVec 5 → BitVec 64),
      ValidMmapAddr (m false) x (4096 * N) →
      (∀ b, Q772.Wrote (fun a => Win B 0x40 a ∨ CtxW a)
        ((mzM (m b) x (4096 * N)).setPermNonFrozen (x + 4096#64) 4096 Perm.rw) (Mt b)) →
      (∀ b, U64At (Mt b) (mallocCtxAddr + 0x28#64) (BitVec.ofNat 64 (N - 1))) →
      (∀ b, U64At (Mt b) (mallocCtxAddr + 0x30#64) (BitVec.ofNat 64 (sh + 1))) →
      (∀ b, U64At (Mt b) (mallocCtxAddr + 0x48#64) (x + 4096#64)) →
      (∀ b (j : BitVec 5), 25 ≤ j.toNat → j ≠ 30#5 → v' b j = v b j) →
      (∀ b, v' b 20#5 = 0x1011000#64) → (∀ b, v' b 21#5 = x + 4096#64) →
      (∀ b, SV (s b) (T b) 0x100bdcc#64 B (Mt b) (v' b) none (mpOs (O b))) → TR k s T Q) :
    TR k s S Q := by
  sorry

end

end Q812AM3
end
