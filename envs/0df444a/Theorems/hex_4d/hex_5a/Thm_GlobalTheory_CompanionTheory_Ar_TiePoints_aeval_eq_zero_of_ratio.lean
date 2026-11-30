-- Prove2me | Theorems.hex_4d.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_aeval_eq_zero_of_ratio
-- name    : GlobalTheory.CompanionTheory.Ar.TiePoints.aeval_eq_zero_of_ratio
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:53:58.057376+00:00
-- url     : https://prove2.me/theorems/4d5a1a62-3a48-4587-b064-99d30fcd2c94
-- title:
--   Tie Points: aeval eq zero of ratio
-- statement:
--   The Tie Points construction uses the aeval eq zero of ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalRingPointsExistsUnique.lean#L125-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalRingPointsExistsUnique.lean#L125-L160

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.TiePoints.aeval_eq_zero_of_ratio {K : Type} [Fintype K] {J : K → Type} (y : (Σ k, J k) → Ω)
    (c : ∀ k, J k) (hy : ∀ k, y ⟨k, c k⟩ ≠ 0) (w : (Σ k, J k) → R) (B : Subring Ω) (φ : B →+* R)
    (b : (Σ k, J k) → B) (hb : ∀ p, (b p : Ω) = y p / y ⟨p.1, c p.1⟩)
    (hw : ∀ p, w p = φ (b p) * w ⟨p.1, c p.1⟩) (g : MvPolynomial (Σ k, J k) ℤ)
    (hg : g ∈ mCoordIdeal y) : aeval w g = 0 := by sorry
