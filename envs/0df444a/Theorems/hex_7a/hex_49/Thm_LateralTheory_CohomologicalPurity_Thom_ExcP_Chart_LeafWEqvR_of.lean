-- Prove2me | Theorems.hex_7a.hex_49.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_LeafWEqvR_of
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafWEqvR_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:00:38.359177+00:00
-- url     : https://prove2.me/theorems/7a492448-6a98-4513-b4e1-d7d9d5865f3f
-- title:
--   Chart: Leaf WEqv R of
-- statement:
--   The Chart construction uses the Leaf WEqv R of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWEqvRPf.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWEqvRPf.lean#L59-L63

import Definitions.hex_7a.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartFactPf
import Definitions.hex_1a.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvRPf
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

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafWEqvR_of (hW : LeafWCech) : LeafWEqvR := by sorry
