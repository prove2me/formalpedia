-- Prove2me | Theorems.hex_ba.hex_95.Thm_GlobalTheory_integrableOn_fundamentalDomain_of_periodic
-- name    : GlobalTheory.integrableOn_fundamentalDomain_of_periodic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:28:22.98796+00:00
-- url     : https://prove2.me/theorems/ba958057-2efa-5099-8cd1-f6f3620d22d8
-- title:
--   Global Theory: integrable On fundamental Domain of periodic
-- statement:
--   The Global Theory construction uses the integrable On fundamental Domain of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicContinuousIntegrableDomain.lean#L7-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicContinuousIntegrableDomain.lean#L7-L28

import Mathlib
import Definitions.hex_70.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicContinuousIntegrableDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
open GlobalTheory

theorem GlobalTheory.integrableOn_fundamentalDomain_of_periodic :
    ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] (F : (Fin g → ℂ) → ℝ)
      (Fd : Set (Fin g → ℂ)), Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ → Continuous F →
      (∀ (l : Λ) z, F (z + l) = F z) → IsAddFundamentalDomain Λ Fd volume →
      IntegrableOn F Fd volume := by sorry
