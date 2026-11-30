-- Prove2me | Theorems.hex_7b.hex_17.Thm_GlobalTheory_T_semidirect_product_homeomorph_of_closed_complement
-- name    : GlobalTheory.T.semidirect_product_homeomorph_of_closed_complement
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:58.718117+00:00
-- url     : https://prove2.me/theorems/7b1722e9-776f-45ec-840e-28213e301b07
-- title:
--   T: semidirect product homeomorph of closed complement
-- statement:
--   The T construction uses the semidirect product homeomorph of closed complement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemidirectProductHomeomorphOfClosedComplementStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemidirectProductHomeomorphOfClosedComplementStatement.lean#L7-L8

import Mathlib
import Definitions.hex_56.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemidirectProductHomeomorphOfClosedComplement
import Mathlib
import Definitions.hex_20.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemidirectProductHomeomorphOfClosedComplementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semidirect_product_homeomorph_of_closed_complement : ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [LocallyCompactSpace Q] [T2Space Q] [SecondCountableTopology Q] (N M : Subgroup Q), IsClosed (N : Set Q) → IsClosed (M : Set Q) → (∀ q, ∃ n ∈ N, ∃ m ∈ M, q = n * m) → (∀ x, x ∈ N → x ∈ M → x = 1) → ∃ Φ : (N × M) ≃ₜ Q, ∀ p, Φ p = (p.1 : Q) * (p.2 : Q) := by sorry
