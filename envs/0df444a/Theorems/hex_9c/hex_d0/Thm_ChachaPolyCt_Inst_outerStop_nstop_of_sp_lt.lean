-- Prove2me | Theorems.hex_9c.hex_d0.Thm_ChachaPolyCt_Inst_outerStop_nstop_of_sp_lt
-- name    : ChachaPolyCt.Inst.outerStop_nstop_of_sp_lt
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:21.898026+00:00
-- url     : https://prove2.me/theorems/9cd02653-d4bf-5d75-a029-0d13fd9bfc03
-- title:
--   The stop of a call entered deeper in the stack is an outer stop
-- statement:
--   For every `Outer`, state `s` and stack pointer `sp` with `sp.toNat < s.sp.toNat`, `OuterStop Outer (NStop Outer s) sp`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.outerStop_nstop_of_sp_lt {Outer : BitVec 64 → Prop} {s : State} {sp : BitVec 64}
    (h : sp.toNat < s.sp.toNat) : Arm64Ct.OuterStop Outer (Arm64Ct.NStop Outer s) sp := by sorry
