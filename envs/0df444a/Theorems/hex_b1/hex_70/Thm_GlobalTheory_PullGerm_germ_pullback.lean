-- Prove2me | Theorems.hex_b1.hex_70.Thm_GlobalTheory_PullGerm_germ_pullback
-- name    : GlobalTheory.PullGerm.germ_pullback
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:43:11.680845+00:00
-- url     : https://prove2.me/theorems/b170966d-4d2f-541d-aaf1-567a12129d35
-- title:
--   Pull Germ: germ pullback
-- statement:
--   The Pull Germ construction uses the germ pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SurjectiveAppTop.lean#L227-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SurjectiveAppTop.lean#L227-L306

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_65.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Jets_SurjectiveAppTopSqCube
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThreePointSeriesExponentialOfDefect
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StalkMapInjectiveOfFlat
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveAppTop
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PullGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt FB ev pt)
open GlobalTheory.FieldBaseChange (constVal gs_scal)

theorem GlobalTheory.PullGerm.germ_pullback : Laws → Laws4 → TwistBCSpanStatement → JetSer.JetAlgSt → JetSer.RepSt → JetSer.SerSt →
    JetSer.SerExSt → JetSer.RosIdSt → FamGerm.GermExSt → PullGermSt := by sorry
