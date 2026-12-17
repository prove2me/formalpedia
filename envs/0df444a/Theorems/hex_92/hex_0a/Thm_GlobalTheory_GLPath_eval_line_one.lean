-- Prove2me | Theorems.hex_92.hex_0a.Thm_GlobalTheory_GLPath_eval_line_one
-- name    : GlobalTheory.GLPath.eval_line_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:38:35.147613+00:00
-- url     : https://prove2.me/theorems/920af956-eb54-57e3-a2e8-3f535d26c9fd
-- title:
--   GLPath: eval line one
-- statement:
--   The GLPath construction uses the eval line one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMatrixUnitsIrreducible.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMatrixUnitsIrreducible.lean#L28-L31

import Mathlib
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_e1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMatrixUnitsIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLPath
open Polynomial

theorem GlobalTheory.GLPath.eval_line_one {L : Type} [Field L] {m : ℕ} (A : Matrix (Fin m) (Fin m) L) (i j : Fin m) :
    eval 1 (line A i j) = A i j := by sorry
