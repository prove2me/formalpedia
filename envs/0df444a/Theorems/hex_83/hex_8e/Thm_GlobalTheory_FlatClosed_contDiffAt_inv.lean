-- Prove2me | Theorems.hex_83.hex_8e.Thm_GlobalTheory_FlatClosed_contDiffAt_inv
-- name    : GlobalTheory.FlatClosed.contDiffAt_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:47:21.402205+00:00
-- url     : https://prove2.me/theorems/838e9efe-9c8d-4b3a-b4b0-9d2231d0e700
-- title:
--   Flat Closed: cont Diff At inv
-- statement:
--   The Flat Closed construction uses the cont Diff At inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormClosedOnCover.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormClosedOnCover.lean#L16-L29

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FlatClosed
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem GlobalTheory.FlatClosed.contDiffAt_inv {ι : Type} [Fintype ι] [DecidableEq ι] {M : X → Matrix ι ι ℝ}
    (h : ∀ a b, ContDiffAt ℝ ∞ (fun y => M y a b) x) (h0 : (M x).det ≠ 0) (a b : ι) :
    ContDiffAt ℝ ∞ (fun y => (M y)⁻¹ a b) x := by sorry
