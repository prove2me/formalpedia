-- Prove2me | Theorems.hex_55.hex_54.Thm_GlobalTheory_Asc_ascent_of_depFixed
-- name    : GlobalTheory.Asc.ascent_of_depFixed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T04:19:23.8463+00:00
-- url     : https://prove2.me/theorems/555412e8-4468-5e5a-9eba-5722d530928e
-- title:
--   Asc: ascent of dep Fixed
-- statement:
--   The Asc construction uses the ascent of dep Fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselPeriodNonvanishingAscentOfDepthData.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselPeriodNonvanishingAscentOfDepthData.lean#L21-L25

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_bd.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodAscentOfTowerRungsStatement
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstRowDataHaveDepthStatement
import Definitions.hex_ba.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockConjugatesSpanDepthDataStatement
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLiftsFixedByCongruenceDepthOfDepthDataStatement
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonvanishingThetaTowerBottomRungStatement
import Definitions.hex_47.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiToBesselNonvanishingTowerStatement
import Definitions.hex_12.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToFourierJacobiNonvanishingTowerStatement
import Definitions.hex_d8.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGoodGridFramesOfDepthFixedStatement
import Definitions.hex_51.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodNonvanishingAscentOfDepthData
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open GlobalTheory GlobalTheory.Asc

theorem GlobalTheory.Asc.ascent_of_depFixed : DepFixed → Ascent := by sorry
