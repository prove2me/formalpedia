-- Prove2me | Theorems.hex_a9.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_exists_analytic_retraction
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Proj.exists_analytic_retraction
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:48:34.960417+00:00
-- url     : https://prove2.me/theorems/a9989937-c8f1-4473-89f8-c6cc067270ba
-- title:
--   Proj: exists analytic retraction
-- statement:
--   The Proj construction uses the exists analytic retraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionFunctorialHolomorphic.lean#L80-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionFunctorialHolomorphic.lean#L80-L101

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Proj

theorem GlobalTheory.CompanionTheory.Ar.PB.Proj.exists_analytic_retraction {D : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {a : (Fin D → ℂ) → E} {w₀ : Fin D → ℂ} (ha : AnalyticAt ℂ a w₀)
    (hker : (fderiv ℂ a w₀).ker = ⊥) :
    ∃ G : E → Fin D → ℂ, AnalyticAt ℂ G (a w₀) ∧ ∀ᶠ w in 𝓝 w₀, G (a w) = w := by sorry
