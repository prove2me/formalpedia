-- Prove2me | Theorems.hex_4b.hex_49.Thm_GlobalTheory_CompanionTheory_AlgCoproduct_exists_isWP
-- name    : GlobalTheory.CompanionTheory.AlgCoproduct.exists_isWP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:19.510151+00:00
-- url     : https://prove2.me/theorems/4b499821-073c-5e13-9951-d0731c4c9d6f
-- title:
--   Alg Coproduct: exists is WP
-- statement:
--   The Alg Coproduct construction uses the exists is WP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIsWP.lean#L11-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIsWP.lean#L11-L61

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_97.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsWP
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlgCoproduct

theorem GlobalTheory.CompanionTheory.AlgCoproduct.exists_isWP : ∀ (A : Type) [CommRing A](B : Type) [CommRing B] [Algebra A B] (n : ℕ),
    ∃ (K : Type) (_ : CommRing K) (_ : Algebra A K) (ι : Fin n → (B →ₐ[A] K)), IsWP ι := by sorry
