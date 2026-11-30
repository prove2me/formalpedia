-- Prove2me | Theorems.hex_99.hex_cc.Thm_GlobalTheory_T_exists_common_nonzero_of_polynomial_on_real_lines
-- name    : GlobalTheory.T.exists_common_nonzero_of_polynomial_on_real_lines
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:19:43.690256+00:00
-- url     : https://prove2.me/theorems/99cc2288-2212-5525-a722-3b92b2617166
-- title:
--   T: exists common nonzero of polynomial on real lines
-- statement:
--   The T construction uses the exists common nonzero of polynomial on real lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCommonNonzeroOfPolynomialOnRealLinesStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCommonNonzeroOfPolynomialOnRealLinesStatement.lean#L5-L6

import Mathlib
import Definitions.hex_1c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonNonzeroOfPolynomialOnRealLines
import Mathlib
import Definitions.hex_62.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonNonzeroOfPolynomialOnRealLinesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_common_nonzero_of_polynomial_on_real_lines : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (ι : Type) [Finite ι] (f : ι → V → ℂ), (∀ i a b, ∃ p : Polynomial ℂ, ∀ s : ℝ, f i (a + s • b) = p.eval (s : ℂ)) → (∀ i, ∃ v, f i v ≠ 0) → ∃ v, ∀ i, f i v ≠ 0 := by sorry
