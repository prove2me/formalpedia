-- Prove2me | Theorems.hex_49.hex_cb.Thm_GlobalTheory_CurvRemainder_re_form_nonneg
-- name    : GlobalTheory.CurvRemainder.re_form_nonneg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:41:09.654045+00:00
-- url     : https://prove2.me/theorems/49cb51d4-fddd-4b3f-b4c5-3049a06a062b
-- title:
--   Curv Remainder: re form nonneg
-- statement:
--   The Curv Remainder construction uses the re form nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedFormDichotomy.lean#L27-L29

import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedFormDichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CurvRemainder
open ComplexConjugate
variable {n : Type} [Fintype n]

theorem GlobalTheory.CurvRemainder.re_form_nonneg {H : Matrix n n ℂ} (hH : H.PosSemidef) (x : n → ℂ) :
    0 ≤ (form H x x).re := by sorry
