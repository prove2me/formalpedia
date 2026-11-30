-- Prove2me | Theorems.hex_53.hex_31.Thm_GlobalTheory_CentralizerSeparable_matrix_eq_aeval_of_commute
-- name    : GlobalTheory.CentralizerSeparable.matrix_eq_aeval_of_commute
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:39:22.715096+00:00
-- url     : https://prove2.me/theorems/53310eda-2c99-4439-b4c4-828246c708a9
-- title:
--   Centralizer Separable: matrix eq aeval of commute
-- statement:
--   The Centralizer Separable construction uses the matrix eq aeval of commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixEqAevalOfCommute.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixEqAevalOfCommute.lean#L6-L11

import Mathlib
import Definitions.hex_83.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAevalOfCommuteOfSeparable
import Definitions.hex_cc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqAevalOfCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CentralizerSeparable

theorem GlobalTheory.CentralizerSeparable.matrix_eq_aeval_of_commute :
    ∀ {k : Type} [Field k] (n : ℕ) (N X : Matrix (Fin n) (Fin n) k), N.charpoly.Separable →
      Commute X N → ∃ q : Polynomial k, X = Polynomial.aeval N q := by sorry
