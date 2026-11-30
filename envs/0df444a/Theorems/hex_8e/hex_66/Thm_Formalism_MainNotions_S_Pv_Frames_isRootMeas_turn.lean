-- Prove2me | Theorems.hex_8e.hex_66.Thm_Formalism_MainNotions_S_Pv_Frames_isRootMeas_turn
-- name    : Formalism.MainNotions.S.Pv.Frames.isRootMeas_turn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:18:29.609547+00:00
-- url     : https://prove2.me/theorems/8e66ba60-edaf-5536-8be6-2bb2e200e483
-- title:
--   Frames: is Root Meas turn
-- statement:
--   The Frames construction uses the is Root Meas turn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTurn.lean#L352-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTurn.lean#L352-L381

import Definitions.hex_fc.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}

theorem Formalism.MainNotions.S.Pv.Frames.isRootMeas_turn (L : LocBessel k r) (ka : ℝ) (hka : 0 < ka) (hc : L.c = ((2 * ka : ℝ) : ℂ))
    {p : Point ℂ (r + 1)} {g : Mx k r} {μR : Measure (Mt k r)} (h : IsRootMeas L p g μR) :
    IsRootMeas (turnL L ka) (turnPt p) (tTi k r * g * tT k r) (μR.map (cA k r)) := by sorry
