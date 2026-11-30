-- Prove2me | Theorems.hex_55.hex_4e.Thm_Formalism_MainNotions_S_Pv_Frames_cAE_coe
-- name    : Formalism.MainNotions.S.Pv.Frames.cAE_coe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:08:06.261043+00:00
-- url     : https://prove2.me/theorems/554eb174-b188-5cf6-a3da-e21bd3b7d28a
-- title:
--   Frames: c AE coe
-- statement:
--   The Frames construction uses the c AE coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesMeas.lean#L70-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesMeas.lean#L70-L70

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_fc.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas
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

theorem Formalism.MainNotions.S.Pv.Frames.cAE_coe : ⇑(cAE k r) = cA k r := by sorry
