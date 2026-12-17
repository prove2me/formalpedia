-- Prove2me | Theorems.hex_c7.hex_f6.Thm_ChachaPolyCt_Inst_envKept_trans
-- name    : ChachaPolyCt.Inst.envKept_trans
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:09.914498+00:00
-- url     : https://prove2.me/theorems/c7f67071-10df-516e-ac03-937c791aee22
-- title:
--   Keeping the environment is transitive
-- statement:
--   If `EnvKept s₀ s₁` and `EnvKept s₁ s₂`, then `EnvKept s₀ s₂`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.envKept_trans {s₀ s₁ s₂ : State} (h₁ : EnvKept s₀ s₁) (h₂ : EnvKept s₁ s₂) :
    EnvKept s₀ s₂ := by sorry
