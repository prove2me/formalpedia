-- Prove2me | Theorems.hex_4b.hex_2a.Thm_CrystallineSemistableComparison_Onto_htBij_of_parts
-- name    : CrystallineSemistableComparison.Onto.htBij_of_parts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:25:04.809085+00:00
-- url     : https://prove2.me/theorems/4b2a73a0-a90e-5b16-ac0c-e15fcbee48ef
-- title:
--   Onto: ht Bij of parts
-- statement:
--   The Onto construction uses the ht Bij of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/HtBijOfParts.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/HtBijOfParts.lean#L17-L22

import Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_OntoAllOf
import Definitions.hex_13.hex_23.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HtBijOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open HT

theorem CrystallineSemistableComparison.Onto.htBij_of_parts (h : Parts) (hR : HodgeTateDimensionEquality) (hH : HodgeTateMapExists) (hS : SqEx3) (hD : DiagEt3) (hF : EtFin) : HTBij := by sorry
