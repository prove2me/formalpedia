-- Prove2me | Theorems.hex_4b.hex_9e.Thm_Formalism_MainNotions_PDVS_points_of_functionModelRallis
-- name    : Formalism.MainNotions.PDVS.points_of_functionModelRallis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:34:53.333335+00:00
-- url     : https://prove2.me/theorems/4b9ee989-52fd-557a-91f1-c0bfbf0a41af
-- title:
--   PDVS: points of function Model Rallis
-- statement:
--   The PDVS construction uses the points of function Model Rallis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FunctionModelRallisFromInputs.lean#L466-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FunctionModelRallisFromInputs.lean#L466-L472

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVS
open Formalism.BasicNotions MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [instance] Loc2.gaGrp Loc2.msQ
open NumberField IsDedekindDomain
variable {D : D7} {X : ThetaX D}

theorem Formalism.MainNotions.PDVS.points_of_functionModelRallis (R : Loc3 D X) (h : FunctionModelRallis D X R) (ht : TripleInnerProductCondition D X R) : PointsLemma D X R := by sorry
