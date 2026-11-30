-- Prove2me | Theorems.hex_d5.hex_2e.Thm_GlobalTheory_setIntegral_mul_right_eq_of_fundamentalDomain
-- name    : GlobalTheory.setIntegral_mul_right_eq_of_fundamentalDomain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:35:38.287462+00:00
-- url     : https://prove2.me/theorems/d52e94cd-8b9b-49ae-8147-019ecd1e3b11
-- title:
--   Global Theory: set Integral mul right eq of fundamental Domain
-- statement:
--   The Global Theory construction uses the set Integral mul right eq of fundamental Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainLineDerivativeIntegral.lean#L5-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainLineDerivativeIntegral.lean#L5-L15

import Mathlib
import Definitions.hex_ae.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainLineDerivativeIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise

theorem GlobalTheory.setIntegral_mul_right_eq_of_fundamentalDomain {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (Γ : Subgroup G) [Countable Γ] (D : Set G)
    (hD : IsFundamentalDomain Γ D μ) (f : G → ℂ) (hf : ∀ δ ∈ Γ, ∀ g, f (δ * g) = f g) (a : G) :
    ∫ g in D, f (g * a) ∂μ = ∫ g in D, f g ∂μ := by sorry
