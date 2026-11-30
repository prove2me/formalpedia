-- Prove2me | Theorems.hex_d5.hex_26.Thm_Formalism_MainNotions_S_Pv_Frames_conjI_apply
-- name    : Formalism.MainNotions.S.Pv.Frames.conjI_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:16:42.86365+00:00
-- url     : https://prove2.me/theorems/d526fd99-a634-4ebe-8983-245d30090fdb
-- title:
--   Frames: conj I apply
-- statement:
--   The Frames construction uses the conj I apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTor.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTor.lean#L45-L47

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S

theorem Formalism.MainNotions.S.Pv.Frames.conjI_apply {k r : ℕ} (M : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (i j : Fin (2 * r + k + 1)) :
    (tTi k r * M * tT k r) i j = star (dT k r i) * M i j * dT k r j := by sorry
