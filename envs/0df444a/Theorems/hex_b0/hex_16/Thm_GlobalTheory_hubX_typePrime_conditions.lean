-- Prove2me | Theorems.hex_b0.hex_16.Thm_GlobalTheory_hubX_typePrime_conditions
-- name    : GlobalTheory.hubX_typePrime_conditions
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:32:42.481777+00:00
-- url     : https://prove2.me/theorems/b016fc52-30e0-54f3-a771-24b57e7b8077
-- title:
--   Global Theory: hub X type Prime conditions
-- statement:
--   The Global Theory construction uses the hub X type Prime conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HubXTypePrimeConditions.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HubXTypePrimeConditions.lean#L15-L34

import Mathlib
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DecompositionInvariantsCondition
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_d6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_SemisimpleDecompositionOf
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypePrimeExceedsConstant
import Definitions.hex_17.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SignsAndJumpSetsAtTypePrimeStatement
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointConditionsOfPointGaloisRepFamiliesStatement
import Definitions.hex_91.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalCompatibilityAtTypesStatement
import Definitions.hex_3f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentConditionsEveryLocalisationStatement
import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HubXTypePrimeConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory

theorem GlobalTheory.hubX_typePrime_conditions : ∀ (D : D7) (L : SizeData₂ D) (HW : HWOf D.loc) (R : KillingConditions.RowK) (X : KillingConditions.HubData D), GlobalTheory.HubX.Canon L HW R X → ParameterChoice' D L → AdmissibleParameterJ.JumpConditions L → EmbeddingTypeJumps.ParametersPolynomiallyBounded L → SumRepresentations.ConclusionG5 D → GlobalTheory.HubX.LgcG D → GlobalTheory.HubX.DepthZeroG D → ∀ CT : ℕ, (CT : ℝ) ≤ L.sc.b → (∀ (i : D.nd.Loc) (k : Fin 2), TwistedPlaces.TwLoc D i → D.nd.l i = D.host.g k → HG D.nd D.naut i → GoodR D.nd i (X.r i) ∧ (∀ π ∈ D.nd.Z i, IsRhoOf D.nd i π (X.ρ i π) ∧ IsSSRep (rhoChiK D i (X.ρ i π))) ∧ ∃ (s S : ℕ) (sg : HeightOneSpectrum (𝓞 D.host.E) → Bool) (U : HeightOneSpectrum (𝓞 D.host.E) → Finset ℤ), X.eta + D.R.t + 1 < s ∧ CT * ((s + S) * (D.R.nV + 1) ^ 2 + (D.R.nV + 1) ^ 3) < D.host.g k ∧ PairedCharacterCondition.SignOK i sg ∧ PairedCharacterCondition.HostJ i (X.r i) X.eta s S sg U ∧ PairedCharacterCondition.SetSQ i (X.r i)) ∧ (X.eta : ℝ) ≤ 2 * L.etaSz := by sorry
