-- Prove2me | Theorems.hex_da.hex_ff.Thm_ChachaPolyCt_Inst_treach_nstop_congr
-- name    : ChachaPolyCt.Inst.treach_nstop_congr
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:51:28.559042+00:00
-- url     : https://prove2.me/theorems/daff9501-f3d7-514f-9348-72edc847ae1e
-- title:
--   Lockstep execution to a nested stop depends only on the entry's return address and stack pointer
-- statement:
--   For every program and `Outer`, pairs of states `s`, `s'`, `S` and postconditions `Q`, `Q'`: if each `s' b` has the return address `x30` and the stack pointer of `s b`, `Q'` implies `Q`, and `TReach prog (fun b => NStop Outer (s' b)) S Q'`, then `TReach prog (fun b => NStop Outer (s b)) S Q`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.treach_nstop_congr {prog : Program} {Outer : BitVec 64 → Prop}
    {s s' S : Bool → State} {Q Q' : (Bool → State) → Prop}
    (h30 : ∀ b, (s' b).regs.read 30 = (s b).regs.read 30) (hsp : ∀ b, (s' b).sp = (s b).sp)
    (hQ : ∀ S', Q' S' → Q S')
    (h : Arm64Ct.TReach prog (fun b => Arm64Ct.NStop Outer (s' b)) S Q') :
    Arm64Ct.TReach prog (fun b => Arm64Ct.NStop Outer (s b)) S Q := by sorry
