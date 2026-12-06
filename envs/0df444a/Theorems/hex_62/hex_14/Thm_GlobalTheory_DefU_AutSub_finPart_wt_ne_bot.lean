-- Prove2me | Theorems.hex_62.hex_14.Thm_GlobalTheory_DefU_AutSub_finPart_wt_ne_bot
-- name    : GlobalTheory.DefU.AutSub.finPart_wt_ne_bot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T22:47:44.490498+00:00
-- url     : https://prove2.me/theorems/62142bf0-18ec-50f6-a8f4-38aad18b655b
-- title:
--   Aut Sub: fin Part wt ne bot
-- statement:
--   The Aut Sub construction uses the fin Part wt ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinitePartAtOwnWeightNeBot.lean#L41-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinitePartAtOwnWeightNeBot.lean#L41-L114

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_ab.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArchimedeanUnitaryPointsEquivUnitaryGroupStatement
import Definitions.hex_88.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultilinearMapOfIsotypicCommutingSubgroupsStatement
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualWeylModuleTensorCoefficientUniversalStatement
import Definitions.hex_c0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ISupRangeWeightMapsEqTopDefiniteUnitaryStatement
import Definitions.hex_f1.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryInfinitePointEqListProdPlacePartsStatement
import Definitions.hex_b2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteUnitaryArchimedeanPointsDistinctPlacesStatement
import Definitions.hex_55.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueWeightDefiniteUnitaryAtStatement
import Definitions.hex_2e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePartAtOwnWeightNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
noncomputable section
open GlobalTheory GlobalTheory.DefU

theorem GlobalTheory.DefU.AutSub.finPart_wt_ne_bot : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (π : AutSub E n),
    π.finPart (AU.mk π).wt ≠ ⊥ := by sorry
