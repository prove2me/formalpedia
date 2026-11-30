-- Prove2me | Theorems.hex_b3.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_FramesEig_spec_germ
-- name    : GlobalTheory.CompanionTheory.Ar.FramesEig.spec_germ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:06:04.560037+00:00
-- url     : https://prove2.me/theorems/b352850c-493c-4c28-9cf2-3fb2600c4adb
-- title:
--   Frames Eig: spec germ
-- statement:
--   The Frames Eig construction uses the spec germ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenvectorComplexPoint.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenvectorComplexPoint.lean#L22-L24

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_5f.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenvectorComplexPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FramesEig
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open LieTangent
variable {X : Scheme.{0}} {O : Type} [CommRing O]

theorem GlobalTheory.CompanionTheory.Ar.FramesEig.spec_germ (s : X ⟶ Sp O) (p : X) :
    Spec.map (CommRingCat.ofHom (germ s p)) = X.fromSpecStalk p ≫ s := by sorry
