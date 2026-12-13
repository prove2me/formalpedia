-- Prove2me | Theorems.hex_5f.hex_84.Thm_Arm64Ct_lowEq_mono
-- name    : Arm64Ct.lowEq_mono
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.096857+00:00
-- url     : https://prove2.me/theorems/5f847433-74ef-53e9-9daa-09a1b1d52e08
-- title:
--   Low equivalence is preserved by enlarging the secret places
-- statement:
--   If `LowEq S s₁ s₂` and every place secret in `S` is secret in `T` (`Secrets.Sub S T`), then `LowEq T s₁ s₂`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.lowEq_mono {S T : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂) (m : Secrets.Sub S T) :
    LowEq T s₁ s₂ := by sorry
