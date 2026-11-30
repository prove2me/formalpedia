-- Prove2me | Theorems.hex_c9.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_KillsAdic_charVal_comp
-- name    : GlobalTheory.CompanionTheory.Ar.KillsAdic.charVal_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:16:54.171834+00:00
-- url     : https://prove2.me/theorems/c9a1f215-3311-5c7c-9ceb-142bcb35e59c
-- title:
--   Kills Adic: char Val comp
-- statement:
--   The Kills Adic construction uses the char Val comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KillsOverOfAdicCompletion.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KillsOverOfAdicCompletion.lean#L21-L25

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f8.hex_37.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EqZeroOfMemMapPow
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_c7.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpecialMapFinite
import Definitions.hex_73.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KillsOverOfAdicCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.KillsAdic
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]

theorem GlobalTheory.CompanionTheory.Ar.KillsAdic.charVal_comp {A A' : Type} [CommRing A] [CommRing A'] {a : Sp A ⟶ S} {a' : Sp A' ⟶ S} (h : A →+* A')
    (e : spMap h ≫ a = a') (t : Over.mk a ⟶ splitTorus S X) (χ : X) :
    charVal ((Over.homMk (spMap h) e : Over.mk a' ⟶ Over.mk a) ≫ t) χ = h (charVal t χ) := by sorry
