-- Prove2me | Theorems.hex_7d.hex_96.Thm_GlobalTheory_T_exists_galois_lift_residue_congruence_padic
-- name    : GlobalTheory.T.exists_galois_lift_residue_congruence_padic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:29:28.989148+00:00
-- url     : https://prove2.me/theorems/7d961d52-f261-587c-abf5-4969a74967d2
-- title:
--   T: exists galois lift residue congruence padic
-- statement:
--   The T construction uses the exists galois lift residue congruence padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisLiftResidueCongruencePadicStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisLiftResidueCongruencePadicStatement.lean#L5-L6

import Mathlib
import Definitions.hex_4c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisLiftResidueCongruencePadic
import Mathlib
import Definitions.hex_f2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisLiftResidueCongruencePadicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_galois_lift_residue_congruence_padic : ∀ (l : ℕ) [Fact l.Prime] (L : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] L] (J : Type) (a b : J → PadicAlgCl l), (∀ j, ‖a j‖ ≤ 1) → (∀ j, ‖b j‖ ≤ 1) → (∀ p : MvPolynomial J (PadicAlgCl l), (∀ n, p.coeff n ∈ L ∧ ‖p.coeff n‖ ≤ 1) → (‖MvPolynomial.eval a p‖ < 1 ↔ ‖MvPolynomial.eval b p‖ < 1)) → ∃ g : PadicAlgCl l ≃ₐ[L] PadicAlgCl l, ∀ j, ‖g (a j) - b j‖ < 1 := by sorry
