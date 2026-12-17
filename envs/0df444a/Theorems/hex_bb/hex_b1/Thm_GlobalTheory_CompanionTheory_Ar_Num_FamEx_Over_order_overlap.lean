-- Prove2me | Theorems.hex_bb.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_Over_order_overlap
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over.order_overlap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:08:48.259485+00:00
-- url     : https://prove2.me/theorems/bbb1186f-e5ee-5752-a9e9-327f2fcf57d1
-- title:
--   Over: order overlap
-- statement:
--   The Over construction uses the order overlap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeTotal.lean#L121-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeTotal.lean#L121-L157

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_d3.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderFlatBaseChangeStatement
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHoldsStatement
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Definitions.hex_a8.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChange
import Definitions.hex_84.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPointsStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_5f.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeSpanStatement
import Definitions.hex_82.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionSubgroupBaseChangeStatement
import Definitions.hex_c6.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianTorsionInjectiveStatement
import Definitions.hex_81.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralPointsEqOfGenericStatement
import Definitions.hex_a7.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeRelayStatement
import Definitions.hex_99.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTorsionNoetherianChartStatement
import Definitions.hex_5e.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeTotal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over.order_overlap {R₁ R₂ R' : Type} [CommRing R₁] [IsDomain R₁] [CommRing R₂] [IsDomain R₂] [CommRing R'] [IsDomain R']
    [Algebra R₁ R'] [Algebra R₂ R'] {T : Type} [CommGroup T] [Finite T] (Γ₁ : QFGroup R₁ T) (Γ₂ : QFGroup R₂ T)
    (Γ' : QFGroup R' T) {F₁ : Γ'.G.left ⟶ Γ₁.G.left} {F₂ : Γ'.G.left ⟶ Γ₂.G.left}
    (hF₁ : Γ'.IsBaseChange Γ₁ (algebraMap R₁ R') F₁) (hF₂ : Γ'.IsBaseChange Γ₂ (algebraMap R₂ R') F₂)
    (fl₁ : Module.Flat R₁ R') (fl₂ : Module.Flat R₂ R') (h : R₂) [IsLocalization.Away h R'] {a : T → R₁}
    (ha : a ∈ Γ₁.btOrder ⊤) :
    ∃ (m : ℕ), ∃ b ∈ Γ₂.btOrder ⊤, ∀ t, algebraMap R₂ R' (b t) = algebraMap R₂ R' h ^ m * algebraMap R₁ R' (a t) := by sorry
