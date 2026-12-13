-- Prove2me | Theorems.hex_5e.hex_7c.Thm_Arm64Ct_step_running
-- name    : Arm64Ct.step_running
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.876354+00:00
-- url     : https://prove2.me/theorems/5e7c229c-bb9d-5091-b28b-1159b49101d7
-- title:
--   A machine step starts from a running state
-- statement:
--   If `Step prog s t` (one step of the semantics), then `s.status = .Running`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.step_running {prog : Program} {s t : State} (h : Step prog s t) :
    s.status = .Running := by
  sorry
