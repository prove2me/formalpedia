-- Prove2me | Theorems.hex_94.hex_58.Thm_GlobalTheory_CompanionTheory_ComplVal_side
-- name    : GlobalTheory.CompanionTheory.ComplVal.side
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:51:19.889446+00:00
-- url     : https://prove2.me/theorems/9458a6a4-0aab-42ed-b563-9aabb32aa370
-- title:
--   Compl Val: side
-- statement:
--   The Compl Val construction uses the side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComplVal.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComplVal.lean#L10-L16

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_bf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValThree
import Definitions.hex_31.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplVal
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ComplVal

theorem GlobalTheory.CompanionTheory.ComplVal.side {T : Type} [CommRing T] (t : T) (hu : ∀ x : T, IsUnit (1 + t * x))
    (f f' a b w E : T) (N : ℕ) (hE : E * E = E) (hab : a * f + b * f' = t ^ N)
    (hw : E * f = t ^ (N + 1) * w) : ∃ c, c * f' = E * f := by sorry
