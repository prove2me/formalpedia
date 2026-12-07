-- Prove2me | Theorems.hex_6a.hex_7b.Thm_GlobalTheory_actualClasses_compactSupport
-- name    : GlobalTheory.actualClasses_compactSupport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:23:59.319973+00:00
-- url     : https://prove2.me/theorems/6a7b2cb8-743c-5d05-84fc-da2fa5587875
-- title:
--   Global Theory: actual Classes compact Support
-- statement:
--   The Global Theory construction uses the actual Classes compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ActualClassesCompactSupport.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ActualClassesCompactSupport.lean#L7-L8

import Mathlib
import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_69.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopFinal
import Definitions.hex_bf.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ActualClassesCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.actualClasses_compactSupport : Formalism.FourierDecayAlt.P5.ThmPActualCpt := by sorry
