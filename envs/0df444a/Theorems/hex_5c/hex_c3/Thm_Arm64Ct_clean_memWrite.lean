-- Prove2me | Theorems.hex_5c.hex_c3.Thm_Arm64Ct_clean_memWrite
-- name    : Arm64Ct.clean_memWrite
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:36.435805+00:00
-- url     : https://prove2.me/theorems/5cc340f3-2d4a-5208-b1b3-f0de3a4a0857
-- title:
--   A memory-write effect is clean
-- statement:
--   For every address `a` and size `n`, `Clean [.memWrite a n]`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about steps, runs, traces and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.clean_memWrite (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  sorry
