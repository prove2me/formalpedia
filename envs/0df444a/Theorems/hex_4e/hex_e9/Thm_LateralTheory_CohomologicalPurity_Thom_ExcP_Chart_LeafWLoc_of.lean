-- Prove2me | Theorems.hex_4e.hex_e9.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_LeafWLoc_of
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafWLoc_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:02:34.183141+00:00
-- url     : https://prove2.me/theorems/4ee9e0a6-145a-5497-a31c-2c664dca9c83
-- title:
--   Chart: Leaf WLoc of
-- statement:
--   The Chart construction uses the Leaf WLoc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWLocPf.lean#L88-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWLocPf.lean#L88-L130

import Definitions.hex_f4.hex_97.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCovPf
import Definitions.hex_8f.hex_02.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafWLoc_of : LeafWLoc := by sorry
