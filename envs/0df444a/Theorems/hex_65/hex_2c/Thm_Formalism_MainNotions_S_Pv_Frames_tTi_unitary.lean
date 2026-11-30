-- Prove2me | Theorems.hex_65.hex_2c.Thm_Formalism_MainNotions_S_Pv_Frames_tTi_unitary
-- name    : Formalism.MainNotions.S.Pv.Frames.tTi_unitary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:39:43.014801+00:00
-- url     : https://prove2.me/theorems/652cf905-605e-5671-9af4-82aa125aaeaf
-- title:
--   Frames: t Ti unitary
-- statement:
--   The Frames construction uses the t Ti unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTor.lean#L133-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTor.lean#L133-L134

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

theorem Formalism.MainNotions.S.Pv.Frames.tTi_unitary (k r : ℕ) : tTi k r ∈ Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ := by sorry
