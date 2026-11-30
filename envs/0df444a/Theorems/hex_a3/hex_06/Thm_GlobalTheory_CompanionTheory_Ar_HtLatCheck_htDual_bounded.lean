-- Prove2me | Theorems.hex_a3.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_HtLatCheck_htDual_bounded
-- name    : GlobalTheory.CompanionTheory.Ar.HtLatCheck.htDual_bounded
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:48:09.89554+00:00
-- url     : https://prove2.me/theorems/a306b868-be9c-5de8-8d57-511627bc3472
-- title:
--   Ht Lat Check: ht Dual bounded
-- statement:
--   The Ht Lat Check construction uses the ht Dual bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/HtWSpanSingleton.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/HtWSpanSingleton.lean#L89-L92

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

theorem GlobalTheory.CompanionTheory.Ar.HtLatCheck.htDual_bounded (q : Cpt ξ) (hn : ∀ w ∈ M.omLat q, n • w ∈ M.htOm L n q) {e : E}
    (he : e ∈ M.htDual L n ρ σ q) {w : Module.Dual Ω E} (hw : w ∈ M.omLat q) : w (n • e) ∈ regAt ξ q := by sorry
