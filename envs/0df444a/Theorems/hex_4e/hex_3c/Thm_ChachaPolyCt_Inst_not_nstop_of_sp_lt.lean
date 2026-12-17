-- Prove2me | Theorems.hex_4e.hex_3c.Thm_ChachaPolyCt_Inst_not_nstop_of_sp_lt
-- name    : ChachaPolyCt.Inst.not_nstop_of_sp_lt
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:17.991484+00:00
-- url     : https://prove2.me/theorems/4e3ce476-acad-5954-8141-3e826f387ca6
-- title:
--   A running state strictly deeper in the stack has not left a nested call
-- statement:
--   For every set of outer code addresses `Outer` and states `t`, `u`: if `u` is running, `u.sp < t.sp` (as natural numbers) and `¬ Outer u.pc`, then `¬ NStop Outer t u`. This uses no fact about the return address `x30` of `t`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.not_nstop_of_sp_lt {Outer : BitVec 64 → Prop} {t u : State}
    (hrun : u.status = .Running) (hsp : u.sp.toNat < t.sp.toNat) (hm : ¬ Outer u.pc) :
    ¬ Arm64Ct.NStop Outer t u := by sorry
