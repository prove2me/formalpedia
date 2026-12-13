-- Prove2me | Theorems.hex_6a.hex_29.Thm_Arm64Ct_read8_write64_off
-- name    : Arm64Ct.read8_write64_off
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.967072+00:00
-- url     : https://prove2.me/theorems/6a29a464-27ad-542b-ba20-46a126187472
-- title:
--   A byte outside a 64-bit write is unchanged
-- statement:
--   If `Off x a 8` (the address `x` is not among the 8 bytes from `a`, modulo $2^{64}$), then `(m.write64 a v).read8 x = m.read8 x`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.read8_write64_off (m : Memory) (a x : BitVec 64) (v : BitVec 64) (h : Off x a 8) :
    (m.write64 a v).read8 x = m.read8 x := by
  sorry
