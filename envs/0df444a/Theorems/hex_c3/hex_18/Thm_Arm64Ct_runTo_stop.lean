-- Prove2me | Theorems.hex_c3.hex_18.Thm_Arm64Ct_runTo_stop
-- name    : Arm64Ct.runTo_stop
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.09021+00:00
-- url     : https://prove2.me/theorems/c3185831-2c98-54c3-9f2e-9d278a5f170f
-- title:
--   A run to a stop ends where the stop holds
-- statement:
--   If `RunTo prog stop s v tr`, then `stop v`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.runTo_stop {prog : Program} {stop : State → Prop} {s v : State} {tr : List Effect}
    (h : RunTo prog stop s v tr) : stop v := by
  sorry
