-- Prove2me | Theorems.hex_50.hex_ae.Thm_Arm64Ct_canRead_of_rwN
-- name    : Arm64Ct.canRead_of_rwN
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.132253+00:00
-- url     : https://prove2.me/theorems/50ae47dd-8e5a-56cd-b933-1bdf2c8ed1f4
-- title:
--   Readable-writable bytes can be read
-- statement:
--   If `RwN m a n`, then `m.canRead a n = true`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.canRead_of_rwN {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canRead a n = true := by
  sorry
