-- Prove2me | Theorems.hex_52.hex_79.Thm_ChachaPolyCt_Inst_lowEq_upd
-- name    : ChachaPolyCt.Inst.lowEq_upd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:48:30.367749+00:00
-- url     : https://prove2.me/theorems/52793568-c24d-5e9f-9ade-51fb90e76846
-- title:
--   Updating registers, stack pointer and program counter of both states keeps low equivalence
-- statement:
--   If `LowEq S s₁ s₂` and register files `r₁`, `r₂` agree on every register that is not secret in `S` (`¬ S.regs i`), then for every `sp` and `pc`, `LowEq S { s₁ with regs := r₁, sp := sp, pc := pc } { s₂ with regs := r₂, sp := sp, pc := pc }`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.lowEq_upd {S : Secrets} {s₁ s₂ : State} (h : Arm64Ct.LowEq S s₁ s₂) (r₁ r₂ : RegFile)
    (hr : ∀ i, ¬ S.regs i → r₁.read i = r₂.read i) (sp pc : BitVec 64) :
    Arm64Ct.LowEq S { s₁ with regs := r₁, sp := sp, pc := pc }
      { s₂ with regs := r₂, sp := sp, pc := pc } := by sorry
