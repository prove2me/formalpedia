-- Prove2me | Theorems.hex_be.hex_97.Thm_CrystallineSemistableComparison_Onto_affRelOf_pf
-- name    : CrystallineSemistableComparison.Onto.affRelOf_pf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:00:45.011552+00:00
-- url     : https://prove2.me/theorems/be970d39-e792-54a2-98df-29796864d137
-- title:
--   Onto: aff Rel Of pf
-- statement:
--   The Onto construction uses the aff Rel Of pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/AffRelOf.lean#L94-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/AffRelOf.lean#L94-L156

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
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
universe w w' w''
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open AffineRelativeForms

theorem CrystallineSemistableComparison.Onto.affRelOf_pf : AffRelOf := by sorry
