-- Prove2me | Theorems.hex_8b.hex_63.Thm_Arm64Ct_treach_done
-- name    : Arm64Ct.treach_done
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:20.456232+00:00
-- url     : https://prove2.me/theorems/8b6394f1-247f-5ece-bffa-e89cfdb951cc
-- title:
--   Lockstep execution of a pair already at its stops
-- statement:
--   If both states of the pair satisfy their stops (`St b (S b)` for each `b`) and `Q S`, then `TReach prog St S Q` (with empty traces).
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about code in memory and lockstep execution; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.treach_done {prog : Program} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} (hs : ∀ b, St b (S b)) (h : Q S) : TReach prog St S Q := by
  sorry
