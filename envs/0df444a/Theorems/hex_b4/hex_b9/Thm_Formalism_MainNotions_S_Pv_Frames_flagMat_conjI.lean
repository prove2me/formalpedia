-- Prove2me | Theorems.hex_b4.hex_b9.Thm_Formalism_MainNotions_S_Pv_Frames_flagMat_conjI
-- name    : Formalism.MainNotions.S.Pv.Frames.flagMat_conjI
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:16:37.845249+00:00
-- url     : https://prove2.me/theorems/b4b995cf-8474-590c-b275-6b2cde1044f5
-- title:
--   Frames: flag Mat conj I
-- statement:
--   The Frames construction uses the flag Mat conj I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTurn.lean#L314-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTurn.lean#L314-L334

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

theorem Formalism.MainNotions.S.Pv.Frames.flagMat_conjI {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (x : Mx k r) (i j : Fin (r + 1)) :
    flagMat k r z (tTi k r * x * tT k r) i j =
      (if i.val < r then star (Complex.I ^ i.val) * Complex.I ^ j.val else 1) * flagMat k r z x i j := by sorry
