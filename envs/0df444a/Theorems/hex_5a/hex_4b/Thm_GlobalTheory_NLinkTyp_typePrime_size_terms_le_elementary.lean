-- Prove2me | Theorems.hex_5a.hex_4b.Thm_GlobalTheory_NLinkTyp_typePrime_size_terms_le_elementary
-- name    : GlobalTheory.NLinkTyp.typePrime_size_terms_le_elementary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:09:50.074482+00:00
-- url     : https://prove2.me/theorems/5a4b0f47-1583-5751-99fc-766b839372a8
-- title:
--   NLink Typ: type Prime size terms le elementary
-- statement:
--   The NLink Typ construction uses the type Prime size terms le elementary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StarBoundOfMultiplicity.lean#L25-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StarBoundOfMultiplicity.lean#L25-L78

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_b0.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_NuHost
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_54.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitBoundOfParamsStatement
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_d6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_SemisimpleDecompositionOf
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_41.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StarBoundOfMultiplicity
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.NLinkTyp

theorem GlobalTheory.NLinkTyp.typePrime_size_terms_le_elementary (n t r nV f η eta vdel constantSecondHub C1 x : ℝ) (hf : f = 2 * n) (hnV0 : 0 ≤ nV) (hnV : nV ≤ 2 * t)
    (hr0 : 0 ≤ r) (hr : r ≤ t) (he0 : 0 ≤ eta) (he : eta ≤ η) (ht1 : 1 ≤ t) (hte : t ≤ η) (hn1 : 1 ≤ n)
    (hnx : n ≤ x ^ C1) (htx : t ≤ x ^ C1) (hv0 : 0 ≤ vdel) (hv : vdel ≤ 2 * t) (hC68 : 0 ≤ constantSecondHub) (hC1 : 1 ≤ C1)
    (hx : 1 ≤ x) :
    4 * f * nV * (constantSecondHub * nV ^ 2 * (nV + eta + t)) + 2 * f * r ^ 2 + 4 * nV * vdel ≤
      (2000 * (constantSecondHub + 1) + 5 * C1) * x ^ (2000 * (constantSecondHub + 1) + 5 * C1) * η := by sorry
