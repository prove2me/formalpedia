-- Prove2me | Theorems.hex_a3.hex_f7.Thm_Arm64Ct_clean_nil
-- name    : Arm64Ct.clean_nil
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.396259+00:00
-- url     : https://prove2.me/theorems/a3f7f62d-6854-5027-b148-c28398cc257f
-- title:
--   The empty trace is clean
-- statement:
--   `Clean []`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.clean_nil : Clean [] := by
  sorry
