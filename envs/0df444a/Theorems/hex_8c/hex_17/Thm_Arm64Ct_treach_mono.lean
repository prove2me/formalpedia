-- Prove2me | Theorems.hex_8c.hex_17.Thm_Arm64Ct_treach_mono
-- name    : Arm64Ct.treach_mono
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:20.648537+00:00
-- url     : https://prove2.me/theorems/8c179191-2d59-5546-81d0-ced1393e00f9
-- title:
--   Lockstep execution with a weaker postcondition
-- statement:
--   If `TReach prog St S Q` and `Q` implies `Q'`, then `TReach prog St S Q'`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about code in memory and lockstep execution; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.treach_mono {prog : Program} {St : Bool → State → Prop} {S : Bool → State}
    {Q Q' : (Bool → State) → Prop} (h : TReach prog St S Q) (hq : ∀ S', Q S' → Q' S') :
    TReach prog St S Q' := by
  sorry
