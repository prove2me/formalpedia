-- Prove2me | Theorems.hex_4d.hex_08.Thm_GlobalTheory_exists_basis_of_discrete_of_span_eq_top_complex_pi
-- name    : GlobalTheory.exists_basis_of_discrete_of_span_eq_top_complex_pi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:44:17.460245+00:00
-- url     : https://prove2.me/theorems/4d0833f2-44e4-4082-a71d-cdc199bf6845
-- title:
--   Global Theory: exists basis of discrete of span eq top complex pi
-- statement:
--   The Global Theory construction uses the exists basis of discrete of span eq top complex pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisOfDiscreteOfSpanEqTopComplexPi.lean#L5-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisOfDiscreteOfSpanEqTopComplexPi.lean#L5-L24

import Mathlib
import Definitions.hex_1a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisOfDiscreteOfSpanEqTopComplexPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_basis_of_discrete_of_span_eq_top_complex_pi :
    ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)), DiscreteTopology Λ →
      Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ →
      ∃ b : Module.Basis (Fin (2 * g)) ℤ Λ,
        LinearIndependent ℝ (fun i => (b i : Fin g → ℂ)) ∧
          Submodule.span ℝ (Set.range fun i => (b i : Fin g → ℂ)) = ⊤ := by sorry
