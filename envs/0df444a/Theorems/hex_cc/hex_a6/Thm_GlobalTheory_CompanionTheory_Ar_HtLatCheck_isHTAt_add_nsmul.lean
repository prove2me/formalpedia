-- Prove2me | Theorems.hex_cc.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_HtLatCheck_isHTAt_add_nsmul
-- name    : GlobalTheory.CompanionTheory.Ar.HtLatCheck.isHTAt_add_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:13:31.556677+00:00
-- url     : https://prove2.me/theorems/cca60aba-056a-522d-8ccb-5f6ecf28211c
-- title:
--   Ht Lat Check: is HTAt add nsmul
-- statement:
--   The Ht Lat Check construction uses the is HTAt add nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/HtWSpanSingleton.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/HtWSpanSingleton.lean#L28-L34

import Mathlib
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_17.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HtWSpanSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtLatCheck
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
variable (M : LieModel G ξ E) (L : LB G.left) (n : ℕ) {O : Type} [CommRing O] (ρ : O →+* Module.End Ω E)
  (σ : O →+* Ω)

theorem GlobalTheory.CompanionTheory.Ar.HtLatCheck.isHTAt_add_nsmul {x : Over.mk ξ ⟶ G} {q : Cpt ξ} {w w' : Module.Dual Ω E}
    (hw : M.IsHTAt L n x q w) (hw' : w' ∈ M.omLat q) : M.IsHTAt L n x q (w + n • w') := by sorry
