-- Prove2me | Theorems.hex_8b.hex_65.Thm_GlobalTheory_CohenStructure_isDomain_mvPowerSeries
-- name    : GlobalTheory.CohenStructure.isDomain_mvPowerSeries
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T00:06:56.608446+00:00
-- url     : https://prove2.me/theorems/8b652983-234f-457b-900a-93e202239e7b
-- title:
--   Cohen Structure: is Domain mv Power Series
-- statement:
--   The Cohen Structure construction uses the is Domain mv Power Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CohenStructureFiniteOverNormalCompleteSubring.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CohenStructureFiniteOverNormalCompleteSubring.lean#L15-L17

import Mathlib
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_49.hex_d2.Def_ReciprocityTheory_AdicCompleteness_IsAdicCompleteComapConstantCoeff
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DvdOfForallSubMulMem
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GraphRingMono
import Definitions.hex_61.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDVROfClosedSubringPrincipal
import Definitions.hex_18.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegrallyClosedPowerSeries
import Definitions.hex_be.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSystemOfParametersInsert
import Definitions.hex_6e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CohenStructureFiniteOverNormalCompleteSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries
open GlobalTheory GlobalTheory.CohenStructure

theorem GlobalTheory.CohenStructure.isDomain_mvPowerSeries (R : Type) [CommRing R] [IsDomain R] (n : ℕ) :
    IsDomain (MvPowerSeries (Fin n) R) := by sorry
