-- Prove2me | Theorems.hex_b4.hex_d6.Thm_P2M_RH_GlobalTheory_LocRatPt_eventually_valuation_le_one_9f99b25c4f9b7804
-- name    : P2M_RH_GlobalTheory_LocRatPt_eventually_valuation_le_one_9f99b25c4f9b7804
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:40:47.523433+00:00
-- url     : https://prove2.me/theorems/b4d6cfd4-1b03-5578-ae43-6d0c34404e61
-- title:
--   P2 M RH Global Theory Loc Rat Pt eventually valuation le one 9f99b25c4f9b7804: P2 M RH Global Theory Loc Rat Pt eventually valuation le one 9f99b25c4f9b7804
-- statement:
--   The P2 M RH Global Theory Loc Rat Pt eventually valuation le one 9f99b25c4f9b7804 construction uses the P2 M RH Global Theory Loc Rat Pt eventually valuation le one 9f99b25c4f9b7804 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/LocalPointsIntegralAlmostAll.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/LocalPointsIntegralAlmostAll.lean#L40-L44

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_00.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_01.hex_34.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CocycleMultiplicative
import Definitions.hex_9e.hex_83.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_LocalPointsIntegralAlmostAll
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocRatPt
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_RH_GlobalTheory_LocRatPt_eventually_valuation_le_one_9f99b25c4f9b7804 (x : E) :
    ∀ᶠ w in (cofinite : Filter (Pl E)), w.valuation E x ≤ 1 := by sorry

alias «GlobalTheory».«LocRatPt».«eventually_valuation_le_one» := P2M_RH_GlobalTheory_LocRatPt_eventually_valuation_le_one_9f99b25c4f9b7804
