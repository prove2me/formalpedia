-- Prove2me | Theorems.hex_58.hex_57.Thm_GlobalTheory_CompanionTheory_ComplVal_compl_val
-- name    : GlobalTheory.CompanionTheory.ComplVal.compl_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:53:29.198504+00:00
-- url     : https://prove2.me/theorems/58572feb-b86b-5e81-9af3-52172aa575d3
-- title:
--   Compl Val: compl val
-- statement:
--   The Compl Val construction uses the compl val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComplVal.lean#L57-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComplVal.lean#L57-L109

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

theorem GlobalTheory.CompanionTheory.ComplVal.compl_val : ∀ (B : Type) [CommRing B] (T : Type) [CommRing T] (π : B) (g : B →+* T), CrystallineSemistableComparison.D.IsCompl π g → VAL π → VAL (g π) := by sorry
