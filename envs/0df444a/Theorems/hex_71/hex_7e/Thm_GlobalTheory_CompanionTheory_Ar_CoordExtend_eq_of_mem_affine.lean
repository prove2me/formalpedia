-- Prove2me | Theorems.hex_71.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_eq_of_mem_affine
-- name    : GlobalTheory.CompanionTheory.Ar.CoordExtend.eq_of_mem_affine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:31:51.420376+00:00
-- url     : https://prove2.me/theorems/717eb259-257e-4a27-9e8e-83b8fc7b9dcf
-- title:
--   Coord Extend: eq of mem affine
-- statement:
--   The Coord Extend construction uses the eq of mem affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L232-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L232-L245

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.CoordExtend
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.CoordExtend.eq_of_mem_affine {C : Type} [Field C] (V : ValuationSubring C)
    (z₁ z₂ : Spec (CommRingCat.of V) ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    (h₁ : centre z₁ ∈ U) (h₂ : centre z₂ ∈ U)
    (e : Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z₁ =
      Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z₂) : z₁ = z₂ := by sorry
