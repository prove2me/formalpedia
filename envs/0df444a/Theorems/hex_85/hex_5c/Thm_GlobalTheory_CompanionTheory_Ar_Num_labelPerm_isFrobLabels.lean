-- Prove2me | Theorems.hex_85.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_Num_labelPerm_isFrobLabels
-- name    : GlobalTheory.CompanionTheory.Ar.Num.labelPerm_isFrobLabels
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:56:55.867712+00:00
-- url     : https://prove2.me/theorems/855c0440-4215-4455-a449-fd9294d068f9
-- title:
--   Num: label Perm is Frob Labels
-- statement:
--   The Num construction uses the label Perm is Frob Labels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrobeniusLabelsShape.lean#L87-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrobeniusLabelsShape.lean#L87-L105

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_26.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
import Definitions.hex_f9.hex_29.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AbelianFrobeniusLiftStatement
import Definitions.hex_8d.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FrobeniusShapeOfSidePreservingStatement
import Definitions.hex_d4.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusLabelsShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E} {l : Level H}

theorem GlobalTheory.CompanionTheory.Ar.Num.labelPerm_isFrobLabels (c : Coeff l) (p : ℕ) (g : E ≃ₐ[ℚ] E)
    (hg : ∀ (O : Type) [CommRing O] (n : Ideal O), n.IsPrime → (p : O) ∈ n → ∀ (τ : 𝓞 E →+* O) (x : 𝓞 E),
      τ (RingOfIntegers.mapRingEquiv g.toRingEquiv x) - τ x ^ p ∈ n) :
    IsFrobLabels c p (labelPerm H g) := by sorry
