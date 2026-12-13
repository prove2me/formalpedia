-- Prove2me | Theorems.hex_72.hex_dc.Thm_Arm64Ct_wrote_write64
-- name    : Arm64Ct.wrote_write64
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.432297+00:00
-- url     : https://prove2.me/theorems/72dcd2d8-ea66-5056-9c52-ca2b19307144
-- title:
--   A 64-bit write inside the footprint
-- statement:
--   If `Wrote A m m'`, the 8 bytes from `a` are readable-writable in `m'` (`RwN m' a 8`) and all lie in `A`, then `Wrote A m (m'.write64 a v)`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.wrote_write64 {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') (a v : BitVec 64)
    (hrw : RwN m' a 8) (hA : ∀ i, i < 8 → A (a + BitVec.ofNat 64 i)) :
    Wrote A m (m'.write64 a v) := by
  sorry
