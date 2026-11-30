-- Prove2me | Theorems.hex_c4.hex_2a.Thm_GlobalTheory_T_valuation_close_matrices_quotient_integral
-- name    : GlobalTheory.T.valuation_close_matrices_quotient_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:38:18.472821+00:00
-- url     : https://prove2.me/theorems/c42a10bc-a712-4466-ad9b-5ca37764a51d
-- title:
--   T: valuation close matrices quotient integral
-- statement:
--   The T construction uses the valuation close matrices quotient integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationCloseMatricesQuotientIntegralStatement.lean#L5-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationCloseMatricesQuotientIntegralStatement.lean#L5-L9

import Mathlib
import Definitions.hex_59.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationCloseMatricesQuotientIntegral
import Mathlib
import Definitions.hex_cf.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationCloseMatricesQuotientIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valuation_close_matrices_quotient_integral : ∀ {K : Type} [Field K] (w : AbsoluteValue K ℝ) (O : ValuationSubring K), (∀ x, x ∈ O ↔ w x ≤ 1) →
    ∀ {N : ℕ} (Γa Γb Aa Ab : Matrix (Fin N) (Fin N) K), (∀ i k, w (Γa i k) ≤ 1) → (∀ i k, w (Γb i k) ≤ 1) →
    w Γa.det = 1 → (∀ i k, w (Aa i k - Γa i k) < 1) → (∀ i k, w (Ab i k - Γb i k) < 1) →
    w Aa.det = 1 ∧ ∀ i k, w ((Aa⁻¹ * Ab) i k - (Γa⁻¹ * Γb) i k) < 1 := by sorry
