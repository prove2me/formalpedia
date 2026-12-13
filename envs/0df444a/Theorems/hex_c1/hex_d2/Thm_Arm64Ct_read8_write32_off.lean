-- Prove2me | Theorems.hex_c1.hex_d2.Thm_Arm64Ct_read8_write32_off
-- name    : Arm64Ct.read8_write32_off
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.134089+00:00
-- url     : https://prove2.me/theorems/c1d2eaa5-c25f-563c-86eb-1a93e4f280c6
-- title:
--   A byte outside a 32-bit write is unchanged
-- statement:
--   If `Off x a 4`, then `(m.write32 a v).read8 x = m.read8 x`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.read8_write32_off (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Off x a 4) :
    (m.write32 a v).read8 x = m.read8 x := by
  sorry
