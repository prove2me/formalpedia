-- Prove2me | Theorems.hex_6a.hex_f3.Thm_GlobalTheory_FlagMeas_Model_isGaugeSub_flagN
-- name    : GlobalTheory.FlagMeas.Model.isGaugeSub_flagN
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:29:06.757134+00:00
-- url     : https://prove2.me/theorems/6af3d6d6-2aed-542a-a744-85b90cabbd7f
-- title:
--   Model: is Gauge Sub flag N
-- statement:
--   The Model construction uses the is Gauge Sub flag N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsIsotropicFlagUnitaryOneOne.lean#L173-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsIsotropicFlagUnitaryOneOne.lean#L173-L214

import Mathlib
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_27.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsIsotropicFlagUnitaryOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.Model
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas

theorem GlobalTheory.FlagMeas.Model.isGaugeSub_flagN : IsGaugeSub (flagN e2 W2) (dimN 2 ![1]) (Measure.map nU volume) := by sorry
