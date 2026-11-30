-- Prove2me | Theorems.hex_4c.hex_3d.Thm_Formalism_MainNotions_S_Pv_Frames_map_cA_haarLie
-- name    : Formalism.MainNotions.S.Pv.Frames.map_cA_haarLie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:08:05.394129+00:00
-- url     : https://prove2.me/theorems/4c3dd4ee-24b9-5488-be77-c5630139fd9c
-- title:
--   Frames: map c A haar Lie
-- statement:
--   The Frames construction uses the map c A haar Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesMeas.lean#L324-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesMeas.lean#L324-L329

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

theorem Formalism.MainNotions.S.Pv.Frames.map_cA_haarLie (κN : ENNReal) : (haarLie (Nset k r) κN).map (cA k r) = haarLie (Nset k r) κN := by sorry
