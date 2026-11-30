-- Prove2me | Theorems.hex_a5.hex_b8.Thm_GlobalTheory_T_perfect_tensor_product
-- name    : GlobalTheory.T.perfect_tensor_product
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:56:12.828267+00:00
-- url     : https://prove2.me/theorems/a5b8b5ee-9c0f-5415-864c-a6949428f3f1
-- title:
--   T: perfect tensor product
-- statement:
--   The T construction uses the perfect tensor product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PerfectTensorProductStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PerfectTensorProductStatement.lean#L7-L8

import Mathlib
import Definitions.hex_68.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectTensorProduct
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_34.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectTensorProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.perfect_tensor_product : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A](B : Type) [CommRing B] [Algebra A B] (K : Type) [CommRing K] [Algebra A K], Pf p A → Pf p B → Pf p K → Pf p (B ⊗[A] K) := by sorry
