-- Prove2me | Theorems.hex_64.hex_be.Thm_GlobalTheory_ColEx_unit_of_ev
-- name    : GlobalTheory.ColEx.unit_of_ev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:58:42.493484+00:00
-- url     : https://prove2.me/theorems/64be2c75-8ec8-57c8-b53b-a0c4b5a69a11
-- title:
--   Col Ex: unit of ev
-- statement:
--   The Col Ex construction uses the unit of ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneAddXPowSubOneMem.lean#L53-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneAddXPowSubOneMem.lean#L53-L79

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_45.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_XMulMemSpanOfColemanLevelsStatement
import Definitions.hex_82.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorIterateSuccCongrFrobeniusStatement
import Definitions.hex_40.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvNormOpEqNrmStatement
import Definitions.hex_b8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsColemanLevelRingBasisOneAddXPowStatement
import Definitions.hex_72.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsAdicCompleteComapConstantCoeff
import Definitions.hex_97.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneAddXPowSubOneMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.ColEx

theorem GlobalTheory.ColEx.unit_of_ev : ∀ (R : Type) [CommRing R] (p n : ℕ) [Fact p.Prime], IsAdicComplete (Ideal.span {(p : R)}) R → ∀ g : PowerSeries R, IsUnit (ev R p n g) → IsUnit g := by sorry
