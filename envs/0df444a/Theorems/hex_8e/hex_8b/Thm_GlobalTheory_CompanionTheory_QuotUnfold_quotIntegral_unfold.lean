-- Prove2me | Theorems.hex_8e.hex_8b.Thm_GlobalTheory_CompanionTheory_QuotUnfold_quotIntegral_unfold
-- name    : GlobalTheory.CompanionTheory.QuotUnfold.quotIntegral_unfold
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:30:38.346366+00:00
-- url     : https://prove2.me/theorems/8e8b146a-ca84-5983-8712-a3455556aba4
-- title:
--   Quot Unfold: quot Integral unfold
-- statement:
--   The Quot Unfold construction uses the quot Integral unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTsumEnormNeTop.lean#L195-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTsumEnormNeTop.lean#L195-L254

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Pointwise
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotUnfold
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Γ Γ₀ : Subgroup G} [Countable Γ] [DiscreteTopology Γ₀]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ] {Fd : Set G} {F : G → ℂ}

theorem GlobalTheory.CompanionTheory.QuotUnfold.quotIntegral_unfold (hle : Γ₀ ≤ Γ) (hFd : IsFundamentalDomain Γ Fd μ) (hF : Measurable F)
    (hFH : ∀ h ∈ Γ₀, ∀ g, F (h * g) = F g)
    (hint : ∫⁻ x in Fd, ∑' q : Γ ⧸ Γ₀.subgroupOf Γ, ‖F (((q.out : Γ) : G)⁻¹ * x)‖ₑ ∂μ ≠ ∞) :
    quotIntegral μ Γ₀ Measure.count F =
      ∫ x in Fd, ∑' q : Γ ⧸ Γ₀.subgroupOf Γ, F (((q.out : Γ) : G)⁻¹ * x) ∂μ := by sorry
