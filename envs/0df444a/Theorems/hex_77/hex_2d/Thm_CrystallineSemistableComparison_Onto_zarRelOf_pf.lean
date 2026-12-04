-- Prove2me | Theorems.hex_77.hex_2d.Thm_CrystallineSemistableComparison_Onto_zarRelOf_pf
-- name    : CrystallineSemistableComparison.Onto.zarRelOf_pf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:20:24.297087+00:00
-- url     : https://prove2.me/theorems/772d9152-6d55-54df-b19f-825f9c7bc32e
-- title:
--   Onto: zar Rel Of pf
-- statement:
--   The Onto construction uses the zar Rel Of pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarRelOf.lean#L53-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarRelOf.lean#L53-L88

import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
import Definitions.hex_c6.hex_ea.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarRelOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open ZariskiRelativeForms

theorem CrystallineSemistableComparison.Onto.zarRelOf_pf : ZarRelOf := by sorry
