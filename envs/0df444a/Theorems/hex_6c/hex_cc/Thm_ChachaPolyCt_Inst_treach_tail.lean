-- Prove2me | Theorems.hex_6c.hex_cc.Thm_ChachaPolyCt_Inst_treach_tail
-- name    : ChachaPolyCt.Inst.treach_tail
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T11:00:10.466912+00:00
-- url     : https://prove2.me/theorems/6ccccc19-6a6a-53ca-b626-d4eadeb166e9
-- title:
--   Lockstep execution across a tail call
-- statement:
--   A tail call into a subroutine with a contract `CtCallOut Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post` ends the nested run of the caller. Suppose both states `T b` are at `entry`, running, loaded, not at their own call stop, entered as the contract requires for a ghost input `p` (`Env`, `PSTATE.DIT` set, 16-byte aligned stack pointer, return address in `retSites`, `Pre p`), low-equivalent for `secIn p`, and that each `T b` has the return address `x30` and the stack pointer of the caller's entry `s b`. If every pair `U` of returns to the caller (`CallStop (s b) (U b)`) that are loaded, low-equivalent for `secOut p w (T false) (U false)` and satisfy `Kept`, unchanged `PSTATE.DIT` and `Post p w` from `T b`, for some ghost output `w`, satisfies `Q`, then `TReach prog (fun b => NStop Outer (s b)) T Q`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.treach_tail {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program}
    {Q : (Bool → State) → Prop}
    {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop}
    {secIn : P → Secrets} {secOut : P → W → State → State → Secrets}
    {Post : P → W → State → State → Prop} {s T : Bool → State}
    (hc : Arm64Ct.CtCallOut Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (p : P)
    (hpc : ∀ b, (T b).pc = entry) (hrun : ∀ b, (T b).status = .Running)
    (hil : ∀ b, Loaded (T b)) (hns : ∀ b, ¬ Arm64Ct.CallStop (T b) (T b))
    (hpre : ∀ b, Env (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ retSites ∧ Pre p (T b))
    (hlow : Arm64Ct.LowEq (secIn p) (T false) (T true))
    (h30 : ∀ b, (T b).regs.read 30 = (s b).regs.read 30) (hsp : ∀ b, (T b).sp = (s b).sp)
    (h : ∀ (w : W) (U : Bool → State), (∀ b, Arm64Ct.CallStop (s b) (U b)) →
      (∀ b, Loaded (U b)) →
      Arm64Ct.LowEq (secOut p w (T false) (U false)) (U false) (U true) →
      (∀ b, Kept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post p w (T b) (U b)) → Q U) :
    Arm64Ct.TReach prog (fun b => Arm64Ct.NStop Outer (s b)) T Q := by sorry
