-- Prove2me | Theorems.hex_be.hex_be.Thm_GlobalTheory_T_polynomial_inclusion_fock_action_comm
-- name    : GlobalTheory.T.polynomial_inclusion_fock_action_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:55:22.971484+00:00
-- url     : https://prove2.me/theorems/bebe4417-e873-5042-b3c1-46a2eb6058f4
-- title:
--   T: polynomial inclusion fock action comm
-- statement:
--   The T construction uses the polynomial inclusion fock action comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionCommStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionCommStatement.lean#L9-L12

import Mathlib
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialInclusionFockActionComm
import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMatTransposeConjTranspose
import Definitions.hex_57.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialInclusionFockActionCommStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl GlobalTheory.FockInclK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polynomial_inclusion_fock_action_comm : ∀ (P Q R S : ℕ) (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) (Y : Mat R S),
    (polIncl P Q r₀ s₀).toLinearMap ∘ₗ fockAct2 P Q R S Y =
      fockAct2 P Q (R + 1) (S + 1) (extMat r₀ s₀ Y) ∘ₗ (polIncl P Q r₀ s₀).toLinearMap := by sorry
