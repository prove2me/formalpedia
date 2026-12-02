-- Prove2me | Theorems.hex_91.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_encard_translates
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.encard_translates
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:23:15.108159+00:00
-- url     : https://prove2.me/theorems/9180787f-3d7e-5830-a784-41e459249870
-- title:
--   Cusp: encard translates
-- statement:
--   The Cusp construction uses the encard translates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FundamentalSetToFundamentalDomain.lean#L23-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FundamentalSetToFundamentalDomain.lean#L23-L97

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_4c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HaarPushforwardEqBallDensityStatement
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_6a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FundamentalSetToFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {G X : Type} [Group G] (p : G → X)

theorem GlobalTheory.CompanionTheory.Ar.Cusp.encard_translates (Γ₀ Γ₁ : Subgroup G) (hle : Γ₁ ≤ Γ₀) (hidx : Γ₁.relIndex Γ₀ ≠ 0)
    (hact : ∀ u a b, p a = p b → p (u * a) = p (u * b)) (S : Set G)
    (hsat : ∀ a b, p a = p b → a ∈ S → b ∈ S)
    (hcov : ∀ a, ∃ γ ∈ Γ₁, γ * a ∈ S)
    (hsep : ∀ a ∈ S, ∀ γ ∈ Γ₁, γ * a ∈ S → p (γ * a) = p a)
    (hfin : (trivPart p Γ₀).Finite) (a : G)
    (hgood : ∀ γ : Γ₀, p ((γ : G) * a) = p a → γ ∈ trivPart p Γ₀) :
    {γ : Γ₀ | (γ : G) * a ∈ S}.encard =
      ((Γ₁.relIndex Γ₀ * Nat.card {z : Γ₀ // z ∈ trivPart p Γ₀ ∧ (z : G) ∈ Γ₁} : ℕ) : ℕ∞) := by sorry
