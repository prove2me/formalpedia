-- Prove2me | Theorems.hex_91.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_spec_germ_fromSpec
-- name    : GlobalTheory.CompanionTheory.Ar.CoordExtend.spec_germ_fromSpec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:12:45.65782+00:00
-- url     : https://prove2.me/theorems/9102bd09-7c3d-4732-a63e-caa4188a69c7
-- title:
--   Coord Extend: spec germ from Spec
-- statement:
--   The Coord Extend construction uses the spec germ from Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L40-L46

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

theorem GlobalTheory.CompanionTheory.Ar.CoordExtend.spec_germ_fromSpec {R : Type} [CommRing R] [IsLocalRing R] (f : Spec (CommRingCat.of R) ⟶ X)
    {U : X.Opens} (hU : IsAffineOpen U) (h : centre f ∈ U) :
    Spec.map (X.presheaf.germ U (centre f) h ≫ valC f) ≫ hU.fromSpec = f := by sorry
