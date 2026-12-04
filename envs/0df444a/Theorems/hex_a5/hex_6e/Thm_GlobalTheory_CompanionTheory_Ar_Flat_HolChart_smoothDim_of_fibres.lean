-- Prove2me | Theorems.hex_a5.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HolChart_smoothDim_of_fibres
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HolChart.smoothDim_of_fibres
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:23:38.898925+00:00
-- url     : https://prove2.me/theorems/a56ea27d-185c-5b75-a19b-f3e96a84eac9
-- title:
--   Hol Chart: smooth Dim of fibres
-- statement:
--   The Hol Chart construction uses the smooth Dim of fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsBdryChartOfHol.lean#L26-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsBdryChartOfHol.lean#L26-L58

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_82.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModelOfIsLieBasis
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_a6.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBdryChartOfHol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory.CompanionTheory.Ar.Flat.BdryModel
open GlobalTheory.CompanionTheory.Ar.Flat.HolChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Flat.HolChart.smoothDim_of_fibres {R : Type} [CommRing R] (t : SAB H (Sp R)) (n : ℕ)
    (hb : ∀ (κ : Type) [Field κ] (f : R →+* κ) (t₀ : SAB H (Sp κ)), SABMap t₀ t (spMap f) →
      ∃ v : Fin n → (epsR κ ⟶ t₀.G), IsLieBasis v) :
    SmoothOfRelativeDimension n t.G.hom := by sorry
