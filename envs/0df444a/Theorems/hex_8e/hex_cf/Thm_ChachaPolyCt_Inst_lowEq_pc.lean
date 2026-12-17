-- Prove2me | Theorems.hex_8e.hex_cf.Thm_ChachaPolyCt_Inst_lowEq_pc
-- name    : ChachaPolyCt.Inst.lowEq_pc
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:52:36.801614+00:00
-- url     : https://prove2.me/theorems/8ecf96e7-6688-5105-96d0-c046d682d8eb
-- title:
--   Setting the program counter of both states keeps low equivalence
-- statement:
--   If `LowEq S s₁ s₂`, then for every address `x`, `LowEq S { s₁ with pc := x } { s₂ with pc := x }`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.lowEq_pc {S : Secrets} {s₁ s₂ : State} (h : Arm64Ct.LowEq S s₁ s₂) (x : BitVec 64) :
    Arm64Ct.LowEq S { s₁ with pc := x } { s₂ with pc := x } := by sorry
