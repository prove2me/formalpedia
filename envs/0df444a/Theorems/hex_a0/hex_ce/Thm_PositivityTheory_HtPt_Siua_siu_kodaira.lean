-- Prove2me | Theorems.hex_a0.hex_ce.Thm_PositivityTheory_HtPt_Siua_siu_kodaira
-- name    : PositivityTheory.HtPt.Siua.siu_kodaira
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:31:39.945609+00:00
-- url     : https://prove2.me/theorems/a0ce4ab3-894a-5735-8f71-538e7434ad43
-- title:
--   Siua: siu kodaira
-- statement:
--   The Siua construction uses the siu kodaira property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/SiuKodaira.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/SiuKodaira.lean#L8-L10

import Definitions.hex_ed.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuaKodOf
import Definitions.hex_03.hex_2b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuSegre
import Definitions.hex_87.hex_af.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuKodaira
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Siua

theorem PositivityTheory.HtPt.Siua.siu_kodaira : VeryAmpleNefPlusAmple.Statement → SectionCount.Statement →
    GroundTheory.Heights₂.Heights.HilbertSamuel.KodairaGeneric.Statement := by sorry
