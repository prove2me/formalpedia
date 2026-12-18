-- Prove2me | Theorems.hex_59.hex_7d.Thm_GlobalTheory_T_hodge_tate_one_of_prismaticDieudonne
-- name    : GlobalTheory.T.hodge_tate_one_of_prismaticDieudonne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:48:55.985694+00:00
-- url     : https://prove2.me/theorems/597d3ff5-c892-5d6d-b7a2-afd62e44f088
-- title:
--   T: hodge tate one of prismatic Dieudonne
-- statement:
--   The T construction uses the hodge tate one of prismatic Dieudonne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateOneOfPrintedResultsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateOneOfPrintedResultsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bf.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateOneOfPublished
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
import Definitions.hex_ec.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateOneOfPrintedResultsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hodge_tate_one_of_prismaticDieudonne : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.PrismaticDieudonnePerfd → GlobalTheory.GroupBplus.GroupAllSt → HTOneSt := by sorry
