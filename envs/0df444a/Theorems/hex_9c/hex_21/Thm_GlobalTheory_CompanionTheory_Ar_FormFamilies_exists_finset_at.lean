-- Prove2me | Theorems.hex_9c.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_exists_finset_at
-- name    : GlobalTheory.CompanionTheory.Ar.FormFamilies.exists_finset_at
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:46:24.858697+00:00
-- url     : https://prove2.me/theorems/9c2194fb-8a44-5e58-ada5-decfc8c649ea
-- title:
--   Form Families: exists finset at
-- statement:
--   The Form Families construction uses the exists finset at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordRelationsHomogeneous.lean#L265-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordRelationsHomogeneous.lean#L265-L320

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBoundStatement
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatchStatement
import Definitions.hex_de.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordRelationsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FormFamilies
open MvPolynomial
variable {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  (y : (Σ k, J k) → Ω)

theorem GlobalTheory.CompanionTheory.Ar.FormFamilies.exists_finset_at [CharZero Ω] (k₀ : K) (hy : ∀ k, ∃ j, y ⟨k, j⟩ ≠ 0)
    (S : Set (MvPolynomial (J k₀) ℤ)) (hS : ∀ f ∈ S, ∃ n, f.IsHomogeneous n)
    (H : ∀ (L : Type) [Field L] [CharZero L] (z : (Σ k, J k) → L),
      z ∈ Small.ptsOver L (mCoordIdeal y) → ∃ f ∈ S, aeval (fun i => z ⟨k₀, i⟩) f ≠ 0)
    (i : J k₀) (hi : y ⟨k₀, i⟩ ≠ 0) :
    ∃ T : Finset (MvPolynomial (J k₀) ℤ), (T : Set _) ⊆ S ∧
      ∀ (L : Type) [Field L] [CharZero L] (z : (Σ k, J k) → L),
        z ∈ Small.ptsOver L (mCoordIdeal y) → z ⟨k₀, i⟩ ≠ 0 →
          ∃ f ∈ T, aeval (fun i => z ⟨k₀, i⟩) f ≠ 0 := by sorry
