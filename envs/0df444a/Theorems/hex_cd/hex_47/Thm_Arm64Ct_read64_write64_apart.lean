-- Prove2me | Theorems.hex_cd.hex_47.Thm_Arm64Ct_read64_write64_apart
-- name    : Arm64Ct.read64_write64_apart
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:36.419467+00:00
-- url     : https://prove2.me/theorems/cd47a4f0-3c21-54c2-8ab8-c1965a71689d
-- title:
--   A 64-bit read apart from a 64-bit write is unchanged
-- statement:
--   If `Apart x 8 a 8` (no byte of the 8 from `x` is among the 8 from `a`), then `(m.write64 a v).read64 x = m.read64 x`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x := by
  sorry
