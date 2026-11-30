-- Prove2me | Theorems.hex_90.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_HtLatCheck_htW_span_singleton
-- name    : GlobalTheory.CompanionTheory.Ar.HtLatCheck.htW_span_singleton
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:59:59.72099+00:00
-- url     : https://prove2.me/theorems/904d7247-2af5-5dd0-895a-b650d7b0e604
-- title:
--   Ht Lat Check: ht W span singleton
-- statement:
--   The Ht Lat Check construction uses the ht W span singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/HtWSpanSingleton.lean#L70-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/HtWSpanSingleton.lean#L70-L87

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

theorem GlobalTheory.CompanionTheory.Ar.HtLatCheck.htW_span_singleton (d : O) (hd : σ d ≠ 0) (q : Cpt ξ) (hσ : ∀ a, σ a ∈ regAt ξ q) :
    M.htW L n ρ σ (Ideal.span {d}) q = (M.htDual L n ρ σ).scale (σ d)⁻¹ q := by sorry
