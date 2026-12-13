-- Prove2me | Theorems.hex_6d.hex_24.Thm_Arm64Ct_runTo_of_reaches
-- name    : Arm64Ct.runTo_of_reaches
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.044247+00:00
-- url     : https://prove2.me/theorems/6d24e756-7ca7-5650-ae00-0333afb4f495
-- title:
--   Demonic reachability of a stop gives a run to it
-- statement:
--   If `StepReachesTrace prog (fun s _ => stop s) s tr` (every execution from `s` reaches a state satisfying `stop`), then there are `t` and `a` with `RunTo prog stop s t a`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.runTo_of_reaches {prog : Program} {stop : State → Prop} {s : State} {tr : List Effect}
    (h : StepReachesTrace prog (fun s _ => stop s) s tr) : ∃ t a, RunTo prog stop s t a := by
  sorry
