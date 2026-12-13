-- Prove2me | Theorems.hex_53.hex_58.Thm_Arm64Ct_wrote_trans
-- name    : Arm64Ct.wrote_trans
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.876518+00:00
-- url     : https://prove2.me/theorems/53585801-cf28-5f21-ac2d-a8fac4c59e94
-- title:
--   Footprints of successive writes combine
-- statement:
--   If `Wrote A m₁ m₂` and `Wrote B m₂ m₃`, then `Wrote (fun x => A x ∨ B x) m₁ m₃`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about memory reads, writes and permissions; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.wrote_trans {A B : BitVec 64 → Prop} {m₁ m₂ m₃ : Memory} (h₁ : Wrote A m₁ m₂)
    (h₂ : Wrote B m₂ m₃) : Wrote (fun x => A x ∨ B x) m₁ m₃ := by
  sorry
