-- Prove2me | Theorems.hex_58.hex_b8.Thm_ChachaPolyCt_Inst_treach_svc_place
-- name    : ChachaPolyCt.Inst.treach_svc_place
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:51:19.403576+00:00
-- url     : https://prove2.me/theorems/58b8ce94-5381-5596-b9a2-673f9c307c18
-- title:
--   One lockstep `mmap` or `mremap` under a deterministic kernel
-- statement:
--   As `treach_svc`, for a kernel with `KernelOk k`, with the hypothesis on effects replaced by: both states have `x8 = nr` with `nr = 216` (`mremap`) or `nr = 222` (`mmap`), `PlacementView (S false) (S true)`, and the kernel's result at `S false` is running. (`KernelOk` makes the two results agree on `x0` and status.)
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.treach_svc_place {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} {base : BitVec 64} {code : Nat → BitVec 8} {len : Nat}
    (hk : Arm64Ct.KernelOk k) (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64)
    (pcv : BitVec 64) (o : Nat) (nr : BitVec 64) (hnro : nr = 216#64 ∨ nr = 222#64)
    (hdec : decode (Arm64Ct.codeWord code o) = some (.system false 0#16))
    (ha : pcv = base + BitVec.ofNat 64 o) (ho : o + 4 ≤ len) (h4 : o % 4 = 0)
    (hg : Arm64Ct.GoodAt base code len S) (hpc : ∀ b, (S b).pc = pcv)
    (hns : ∀ b, ¬ St b (S b))
    (hnr : ∀ b, (S b).regs.read 8 = nr) (hpv : Arm64Ct.PlacementView (S false) (S true))
    (hrun : (k (S false)).status = .Running)
    (h : Arm64Ct.TReach (kernelProgram k) St (fun b => wrapSvcState (S b) (k (S b))) Q) :
    Arm64Ct.TReach (kernelProgram k) St S Q := by sorry
