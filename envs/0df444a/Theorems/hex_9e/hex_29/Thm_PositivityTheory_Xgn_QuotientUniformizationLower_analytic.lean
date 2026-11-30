-- Prove2me | Theorems.hex_9e.hex_29.Thm_PositivityTheory_Xgn_QuotientUniformizationLower_analytic
-- name    : PositivityTheory.Xgn.QuotientUniformizationLower.analytic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:13:24.207112+00:00
-- url     : https://prove2.me/theorems/9e29e99c-8ae6-5029-9779-ffe734ea5e5e
-- title:
--   Quotient Uniformization Lower: analytic
-- statement:
--   The Quotient Uniformization Lower construction uses the analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/QuotientUniformizationLower.lean#L136-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/QuotientUniformizationLower.lean#L136-L240

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_c5.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPushAlongMap
import Definitions.hex_09.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactSphere
import Definitions.hex_28.hex_3c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_QuotientUniformizationLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.QuotientUniformizationLower
open scoped ComplexOrder

theorem PositivityTheory.Xgn.QuotientUniformizationLower.analytic {U : Type} [MetricSpace U] [ProperSpace U] (o : U) {N g : ℕ}
    (b : U → Fin N → Fin g → ℂ) (hb : ∀ i j, ContinuousOn (fun u => b u i j) (ball o 1))
    (Γ : U → Matrix (Fin N) (Fin N) ℂ) (hΓ : ∀ i j, ContinuousOn (fun u => Γ u i j) (ball o 1))
    (hc : ∀ u ∈ ball o 1, ∃ core : InnerProductSpace.Core ℂ (Fin g → ℂ),
      ∀ i j, Γ u i j = core.inner (b u i) (b u j))
    (h0 : LinearIndependent ℂ (b o) ∧ Submodule.span ℂ (Set.range (b o)) = ⊤) :
    ∃ ρ Kc : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 < Kc ∧ ∀ u ∈ ball o ρ, ∀ core : InnerProductSpace.Core ℂ (Fin g → ℂ),
      (∀ i j, Γ u i j = core.inner (b u i) (b u j)) → ∀ x : Fin g → ℂ,
        ∑ i, ‖x i‖ ^ 2 ≤ Kc * (core.inner x x).re := by sorry
