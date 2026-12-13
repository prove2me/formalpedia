-- Prove2me | Theorems.hex_cd.hex_9a.Thm_Arm64Ct_isRw_write8
-- name    : Arm64Ct.isRw_write8
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.854803+00:00
-- url     : https://prove2.me/theorems/cd9a248d-8842-5416-a9ad-a2f15ac2c75a
-- title:
--   Writing a byte keeps readable-writable bytes readable-writable
-- statement:
--   If `IsRw m x`, then `IsRw (m.write8 a v) x`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.isRw_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m x) :
    IsRw (m.write8 a v) x := by
  sorry
