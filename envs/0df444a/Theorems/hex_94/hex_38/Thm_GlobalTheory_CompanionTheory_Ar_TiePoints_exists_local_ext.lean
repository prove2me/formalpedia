-- Prove2me | Theorems.hex_94.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_exists_local_ext
-- name    : GlobalTheory.CompanionTheory.Ar.TiePoints.exists_local_ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:15:09.037834+00:00
-- url     : https://prove2.me/theorems/9438f795-e6c7-411b-b376-1ccd13fca80f
-- title:
--   Tie Points: exists local ext
-- statement:
--   The Tie Points construction uses the exists local ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalRingPointsExistsUnique.lean#L270-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalRingPointsExistsUnique.lean#L270-L311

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
variable {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}

theorem GlobalTheory.CompanionTheory.Ar.TiePoints.exists_local_ext {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
    (T : CoordTie o ξ x) {c : κ} {p : Cpt ξ} (hp : InChart ξ x c p)
    (ψ : Algebra.adjoin o (Set.range fun j => x j / x c) →+* R)
    (hψ : ∀ s, IsUnit (ψ s) ↔ unitAt ξ p (s : Ω)) :
    ∃ φ : regAt ξ p →+* R, IsLocalHom φ ∧
      ∀ (s : Algebra.adjoin o (Set.range fun j => x j / x c)) (hs : (s : Ω) ∈ regAt ξ p),
        φ ⟨s, hs⟩ = ψ s := by sorry
