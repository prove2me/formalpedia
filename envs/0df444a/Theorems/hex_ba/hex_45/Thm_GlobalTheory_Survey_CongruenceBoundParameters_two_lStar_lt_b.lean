-- Prove2me | Theorems.hex_ba.hex_45.Thm_GlobalTheory_Survey_CongruenceBoundParameters_two_lStar_lt_b
-- name    : GlobalTheory.Survey.CongruenceBoundParameters.two_lStar_lt_b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:55:00.203574+00:00
-- url     : https://prove2.me/theorems/ba454f95-d7d4-410d-b7c4-a50d2e3ad7fd
-- title:
--   Congruence Bound Parameters: two l Star lt b
-- statement:
--   The Congruence Bound Parameters construction uses the two l Star lt b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/CongruenceBoundParameters.lean#L51-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/CongruenceBoundParameters.lean#L51-L69

import Mathlib
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_d7.hex_92.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CongruenceBoundParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke.BaseSizes
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.CongruenceBoundParameters

theorem GlobalTheory.Survey.CongruenceBoundParameters.two_lStar_lt_b {D : D7} (L : SizeData₂ D) : 2 * LevelStarExponents.lStar L < Real.exp L.sc.L := by sorry
