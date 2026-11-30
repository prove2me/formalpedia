-- Prove2me | Theorems.hex_8b.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_uncentre_recentre
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeMetric.uncentre_recentre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:00:55.838864+00:00
-- url     : https://prove2.me/theorems/8b217356-08d3-5285-9800-e94d0fc77821
-- title:
--   Hodge Metric: uncentre recentre
-- statement:
--   The Hodge Metric construction uses the uncentre recentre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramComparisonBound.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramComparisonBound.lean#L21-L27

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_c1.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBoundEventuallyBounds
import Definitions.hex_13.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramComparisonBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric

theorem GlobalTheory.CompanionTheory.Ar.HodgeMetric.uncentre_recentre {n : ℕ} (t₀ : Fin n → ℂ) {ρ : ℝ} (hρ : 0 < ρ) (π : Equiv.Perm (Fin n)) (u : Fin n → ℂ) :
    uncentre t₀ ρ π (recentre t₀ ρ π u) = u := by sorry
