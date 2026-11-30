-- Prove2me | Theorems.hex_48.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_chart_form
-- name    : GlobalTheory.CompanionTheory.Ar.TieValue.chart_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:16:28.818296+00:00
-- url     : https://prove2.me/theorems/48e080d3-9465-4614-a954-f6c305293e8e
-- title:
--   Tie Value: chart form
-- statement:
--   The Tie Value construction uses the chart form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValAtIffValueAt.lean#L123-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValAtIffValueAt.lean#L123-L150

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_5a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TieValue
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.TieValue.chart_form (y : (Σ k, J k) → Ω) (c : ∀ k, J k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {t : Ω}
    (ht : t ∈ Algebra.adjoin ℤ (Set.range fun j : (∀ k, J k) =>
      (∏ k, y ⟨k, j k⟩) / ∏ k, y ⟨k, c k⟩)) :
    ∃ (d : K → ℕ) (G : MRing J), IsMultiHomog G d ∧
      MvPolynomial.eval₂ (Int.castRingHom Ω) (fun p => y p / y ⟨p.1, c p.1⟩) G = t := by sorry
