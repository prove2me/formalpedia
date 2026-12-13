-- Prove2me | Theorems.hex_98.hex_8d.Thm_Arm64Ct_read64_write64_same
-- name    : Arm64Ct.read64_write64_same
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.944533+00:00
-- url     : https://prove2.me/theorems/988dd1ce-61e4-5c72-91f1-8c1f06abad47
-- title:
--   Reading back a 64-bit write
-- statement:
--   `(m.write64 a v).read64 a = v`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  sorry
