-- Prove2me | Theorems.hex_7c.hex_ba.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_LeafChartFact_of
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.LeafChartFact_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:13.525586+00:00
-- url     : https://prove2.me/theorems/7cbacef5-9a0b-5c8b-9b23-e1d136fd200c
-- title:
--   Exc P: Leaf Chart Fact of
-- statement:
--   The Exc P construction uses the Leaf Chart Fact of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChartFactPf.lean#L98-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChartFactPf.lean#L98-L111

import Definitions.hex_7b.hex_a3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPPf
import Definitions.hex_7a.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartFactPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP
open Chart

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.LeafChartFact_of (hG : LeafGeo) (hC : LeafWCov) (hR : LeafWEqvR) (hL : LeafWEqvL) :
    LeafChartFact := by sorry
