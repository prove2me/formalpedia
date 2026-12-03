-- Prove2me | Theorems.hex_9b.hex_eb.Thm_PositivityTheory_Xgn_ModelPushforward_sum_subring
-- name    : PositivityTheory.Xgn.ModelPushforward.sum_subring
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:36:42.210847+00:00
-- url     : https://prove2.me/theorems/9bebe5dc-51ad-5f56-b6cb-7e4d8c4003ce
-- title:
--   Model Pushforward: sum subring
-- statement:
--   The Model Pushforward construction uses the sum subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ModelPushforwardFibreDegree.lean#L523-L542
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ModelPushforwardFibreDegree.lean#L523-L542

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_4e.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpVerticalFibre
import Definitions.hex_85.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_5a.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimGe
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_de.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalFiniteRank
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_0d.hex_25.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSDivcyclehomloc
import Definitions.hex_7e.hex_1d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelPushforwardFibreDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ModelPushforward
noncomputable section
variable {L : Type} [Field L]

theorem PositivityTheory.Xgn.ModelPushforward.sum_subring {A B : Subring L} (h : A ≤ B) [IsLocalRing A] [IsNoetherianRing A]
    (hdim : ringKrullDim A = 1) (hfin : letI := inclAlg h; Module.Finite A B) {I : Type} [Fintype I]
    (𝔪 : I → Ideal B) (hmax : ∀ i, (𝔪 i).IsMaximal) (hinj : Function.Injective 𝔪)
    (hsurj : ∀ M : Ideal B, M.IsMaximal → ∃ i, M = 𝔪 i) (D : I → Subring L) (hBD : ∀ i, B ≤ D i)
    (hloc : ∀ i, haveI := (hmax i).isPrime; letI := inclAlg (hBD i)
      IsLocalization.AtPrime (D i) (𝔪 i))
    (n : I → ℕ) (hn : ∀ i, letI := inclAlg h; Module.length A (B ⧸ 𝔪 i) = n i) (δ : ℕ)
    (hδ : letI := inclAlg h; Module.finrank A B = δ) (α : L) (hα : α ∈ A) (h0 : α ≠ 0) :
    ∑ i, Ring.ord (D i) ⟨α, hBD i (h hα)⟩ * (n i : ℕ∞) = (δ : ℕ∞) * Ring.ord A ⟨α, hα⟩ := by sorry
