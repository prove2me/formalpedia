-- Prove2me | Theorems.hex_b4.hex_f8.Thm_ChachaPolyCt_Inst_plainCall_of_treach
-- name    : ChachaPolyCt.Inst.plainCall_of_treach
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:48:14.536873+00:00
-- url     : https://prove2.me/theorems/b4f8eaa2-abaf-5ac4-a34a-0847435f6993
-- title:
--   A leaf contract of the executable from lockstep execution
-- statement:
--   For a deterministic kernel `k`, `PlainCall (kernelProgram k) entry sh pre secOut post` holds when: for every ghost argument `p` and every pair of states `s` at `entry` that are running, have `ImageLoaded`, are not at their own call stop, and satisfy `EnvOk`, `PSTATE.DIT` set, a 16-byte aligned stack pointer, return address in `returnSites entry`, `PlainPre p.sec p.stackLo (sh p)` and `pre p`, and that are low-equivalent for `p.sec`, lockstep execution `TReach (kernelProgram k) (fun b => NStop InMain (s b)) s` reaches a pair `S'` of returns (`CallStop (s b) (S' b)`) with both images loaded, low-equivalent for `secOut p (s false)`, and each with unchanged `PSTATE.DIT`, `PlainPost p.stackLo (sh p) (s b) (S' b)` and `post p (s b) (S' b)`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.plainCall_of_treach (k : State → State) {α : Type} {entry : BitVec 64}
    {sh : PlainArgs α → PlainShape} {pre : PlainArgs α → State → Prop}
    {secOut : PlainArgs α → State → Secrets} {post : PlainArgs α → State → State → Prop}
    (H : ∀ (p : PlainArgs α) (s : Bool → State), (∀ b, (s b).pc = entry) →
      (∀ b, (s b).status = .Running) → (∀ b, ImageLoaded (s b)) →
      (∀ b, ¬ Arm64Ct.CallStop (s b) (s b)) →
      (∀ b, EnvOk (s b) ∧ (s b).dit = true ∧ (s b).sp.toNat % 16 = 0 ∧
        (s b).regs.read 30 ∈ returnSites entry ∧ PlainPre p.sec p.stackLo (sh p) (s b) ∧
        pre p (s b)) →
      Arm64Ct.LowEq p.sec (s false) (s true) →
      Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) s (fun S' =>
        (∀ b, Arm64Ct.CallStop (s b) (S' b)) ∧ ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
        Arm64Ct.LowEq (secOut p (s false)) (S' false) (S' true) ∧
        ∀ b, (S' b).dit = (s b).dit ∧ PlainPost p.stackLo (sh p) (s b) (S' b) ∧
          post p (s b) (S' b))) :
    PlainCall (kernelProgram k) entry sh pre secOut post := by sorry
