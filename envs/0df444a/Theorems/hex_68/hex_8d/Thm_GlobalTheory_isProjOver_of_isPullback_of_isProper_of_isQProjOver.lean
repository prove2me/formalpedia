-- Prove2me | Theorems.hex_68.hex_8d.Thm_GlobalTheory_isProjOver_of_isPullback_of_isProper_of_isQProjOver
-- name    : GlobalTheory.isProjOver_of_isPullback_of_isProper_of_isQProjOver
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:36:27.34951+00:00
-- url     : https://prove2.me/theorems/688d4eac-04b2-5794-aa6b-e4e56ebea351
-- title:
--   Global Theory: is Proj Over of is Pullback of is Proper of is QProj Over
-- statement:
--   The Global Theory construction uses the is Proj Over of is Pullback of is Proper of is QProj Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsProjOverBaseChangeOfProperQuasiProjective.lean#L68-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsProjOverBaseChangeOfProperQuasiProjective.lean#L68-L90

import Mathlib
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_b2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverBaseChangeAndFiniteRestrict
import Definitions.hex_6d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjOverBaseChangeOfProperQuasiProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits

theorem GlobalTheory.isProjOver_of_isPullback_of_isProper_of_isQProjOver :
    ∀ (R A : Type) [CommRing R] [CommRing A] (S : Scheme.{0}) (s : S ⟶ _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp R) (G : Over S)
      (y : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp A ⟶ S) (B : Over (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp A)) (φ : B.left ⟶ G.left), IsProper G.hom →
      _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsQProjOver (G.hom ≫ s) → IsPullback φ B.hom G.hom y → _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsProjOver B.hom := by sorry
