-- Prove2me | Theorems.hex_c2.hex_fb.Thm_ChachaPolyCt_Inst_ctCall_pre_mono
-- name    : ChachaPolyCt.Inst.ctCall_pre_mono
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:52:27.072151+00:00
-- url     : https://prove2.me/theorems/c2fbcfa0-164e-511f-9e6d-d6df548a05ac
-- title:
--   A callee contract with a stronger precondition
-- statement:
--   If `CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post` and `Pre' p s` implies `Pre p s` for all `p`, `s`, then the same contract holds with `Pre'` for `Pre`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.ctCall_pre_mono {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program} {entry : BitVec 64}
    {P : Type} {Pre Pre' : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → State → State → Secrets} {Post : P → State → State → Prop}
    (h : Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (hm : ∀ p s, Pre' p s → Pre p s) :
    Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre' secIn secOut Post := by sorry
