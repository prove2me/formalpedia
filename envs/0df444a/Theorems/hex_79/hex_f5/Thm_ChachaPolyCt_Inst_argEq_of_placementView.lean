-- Prove2me | Theorems.hex_79.hex_f5.Thm_ChachaPolyCt_Inst_argEq_of_placementView
-- name    : ChachaPolyCt.Inst.argEq_of_placementView
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:50:05.76666+00:00
-- url     : https://prove2.me/theorems/79f57a7a-5c23-529d-9beb-cef64ad0f03b
-- title:
--   States with the same placement view agree on the system-call arguments
-- statement:
--   If `PlacementView s₁ s₂`, then `ArgEq s₁ s₂`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract
import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem ChachaPolyCt.Inst.argEq_of_placementView {s₁ s₂ : State} (h : Arm64Ct.PlacementView s₁ s₂) :
    ArgEq s₁ s₂ := by sorry
