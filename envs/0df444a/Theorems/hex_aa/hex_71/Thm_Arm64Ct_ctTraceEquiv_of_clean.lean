-- Prove2me | Theorems.hex_aa.hex_71.Thm_Arm64Ct_ctTraceEquiv_of_clean
-- name    : Arm64Ct.ctTraceEquiv_of_clean
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.143303+00:00
-- url     : https://prove2.me/theorems/aa719912-6e13-54d5-9aa9-fb58e752d23c
-- title:
--   A clean trace is constant-time equivalent to itself
-- statement:
--   If `Clean tr` (every effect of `tr` is fixed by `ctEffect?`), then `ctTraceEquiv tr tr`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  sorry
