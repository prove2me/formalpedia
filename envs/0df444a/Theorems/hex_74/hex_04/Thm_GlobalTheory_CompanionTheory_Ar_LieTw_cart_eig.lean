-- Prove2me | Theorems.hex_74.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_cart_eig
-- name    : GlobalTheory.CompanionTheory.Ar.LieTw.cart_eig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:47:50.768951+00:00
-- url     : https://prove2.me/theorems/7404b777-9b8c-5e5b-b728-ecc735190fe2
-- title:
--   Lie Tw: cart eig
-- statement:
--   The Lie Tw construction uses the cart eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistedHodgeCptCompare.lean#L224-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistedHodgeCptCompare.lean#L224-L234

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_0a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMap
import Definitions.hex_72.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieTw

theorem GlobalTheory.CompanionTheory.Ar.LieTw.cart_eig {S₁ S₂ : Scheme.{0}} {G₁ : Over S₁} {G₂ : Over S₂} {f : S₁ ⟶ S₂} {φ : G₁.left ⟶ G₂.left}
    (hp : IsPullback φ G₁.hom G₂.hom f) {T : Scheme.{0}} (a₁ : G₁ ⟶ G₁) (a₂ : G₂.left ⟶ G₂.left)
    (ha : a₁.left ≫ φ = φ ≫ a₂) (p : T ⟶ G₁.left) (r : T ⟶ T) (hr : r ≫ p ≫ G₁.hom = p ≫ G₁.hom) :
    p ≫ a₁.left = r ≫ p ↔ (p ≫ φ) ≫ a₂ = r ≫ p ≫ φ := by sorry
