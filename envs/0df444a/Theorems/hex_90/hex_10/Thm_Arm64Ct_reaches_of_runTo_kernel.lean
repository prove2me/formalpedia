-- Prove2me | Theorems.hex_90.hex_10.Thm_Arm64Ct_reaches_of_runTo_kernel
-- name    : Arm64Ct.reaches_of_runTo_kernel
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:36.317659+00:00
-- url     : https://prove2.me/theorems/90105743-9a4d-519c-a690-156e6b82a569
-- title:
--   Under a deterministic kernel, a run to a stop gives demonic reachability of it
-- statement:
--   For every kernel `k`, if `RunTo (kernelProgram k) stop s t a`, then `StepReachesTrace (kernelProgram k) (fun s _ => stop s) s tr` for every starting trace `tr`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.reaches_of_runTo_kernel (k : State → State) {stop : State → Prop} {s t : State}
    {a : List Effect} (h : RunTo (kernelProgram k) stop s t a) (tr : List Effect) :
    StepReachesTrace (kernelProgram k) (fun s _ => stop s) s tr := by
  sorry
