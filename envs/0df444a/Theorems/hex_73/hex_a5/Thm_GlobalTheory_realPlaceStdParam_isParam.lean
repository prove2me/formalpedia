-- Prove2me | Theorems.hex_73.hex_a5.Thm_GlobalTheory_realPlaceStdParam_isParam
-- name    : GlobalTheory.realPlaceStdParam_isParam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:40:15.868182+00:00
-- url     : https://prove2.me/theorems/73a59718-4cdc-554a-b930-0f29c1e74e3f
-- title:
--   Global Theory: real Place Std Param is Param
-- statement:
--   The Global Theory construction uses the real Place Std Param is Param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealPlaceStdParamIsParam.lean#L19-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealPlaceStdParamIsParam.lean#L19-L47

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_96.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyGrpData
import Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyFockModelOfUnitaryPairCoversStatement
import Definitions.hex_a5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceStdParamIsParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory

theorem GlobalTheory.realPlaceStdParam_isParam (p q : ℕ) : IsParam (realPlaceStdParam p q) := by sorry
