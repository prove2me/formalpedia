-- Prove2me | Theorems.hex_7b.hex_7e.Thm_GlobalTheory_TwistIntegral_setIntegral_eq_zero_of_twist
-- name    : GlobalTheory.TwistIntegral.setIntegral_eq_zero_of_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:49:03.702408+00:00
-- url     : https://prove2.me/theorems/7b7ea9b2-e65a-524c-b711-00a76089076f
-- title:
--   Twist Integral: set Integral eq zero of twist
-- statement:
--   The Twist Integral construction uses the set Integral eq zero of twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralZeroOfTwistedPeriodic.lean#L13-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralZeroOfTwistedPeriodic.lean#L13-L39

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralZeroOfTwistedPeriodic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open scoped Pointwise
open GlobalTheory GlobalTheory.TwistIntegral

theorem GlobalTheory.TwistIntegral.setIntegral_eq_zero_of_twist : ∀ {g : ℕ} (M : Submodule ℤ (Fl g)), IsLat M → ∀ (D : Set (Fl g)),
    IsAddFundamentalDomain M D volume → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (ψ : Fl g → V) (l₀ : Fl g) (a : ℂ), (∀ l ∈ M, ∀ x, ψ (x + l) = ψ x) → (∀ x, ψ (x + l₀) = a • ψ x) →
    a ≠ 1 → ∫ x in D, ψ x = 0 := by sorry
