-- Prove2me | Theorems.hex_4a.hex_d3.Thm_Arm64Ct_codeAt_wrote
-- name    : Arm64Ct.codeAt_wrote
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:19.954337+00:00
-- url     : https://prove2.me/theorems/4ad3fc77-3613-5ec5-b15b-45a77060a982
-- title:
--   Writes to readable-writable bytes leave code in memory unchanged
-- statement:
--   If `CodeAt m base code len`, `Wrote A m m'`, and every byte of `A` is `IsRw` in `m`, then `CodeAt m' base code len`. Code bytes are not writable, so they lie outside `A`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about code in memory and lockstep execution; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.codeAt_wrote {A : BitVec 64 → Prop} {m m' : Memory} {base : BitVec 64}
    {code : Nat → BitVec 8} {len : Nat} (hc : CodeAt m base code len) (hw : Wrote A m m')
    (hA : ∀ a, A a → IsRw m a) : CodeAt m' base code len := by sorry
