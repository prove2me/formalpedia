-- Prove2me | Theorems.hex_74.hex_4b.Thm_Arm64Ct_step_det_kernel
-- name    : Arm64Ct.step_det_kernel
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.066749+00:00
-- url     : https://prove2.me/theorems/744b7d37-cfe3-54ea-bf1b-8150a00f524e
-- title:
--   Steps under a deterministic kernel are deterministic
-- statement:
--   For every kernel `k : State → State`, two steps of `kernelProgram k` from the same state reach the same state.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.step_det_kernel (k : State → State) {s t u : State}
    (h1 : Step (kernelProgram k) s t) (h2 : Step (kernelProgram k) s u) : t = u := by
  sorry
