-- Prove2me | Theorems.hex_cc.hex_ae.Thm_Arm64Ct_read8_write8
-- name    : Arm64Ct.read8_write8
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.426791+00:00
-- url     : https://prove2.me/theorems/ccae59ce-ff33-50d2-b533-ce88a218ed0a
-- title:
--   Reading a byte after writing a byte
-- statement:
--   `(m.write8 a v).read8 x` is `v` if `x = a` and `m.read8 x` otherwise.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  sorry
