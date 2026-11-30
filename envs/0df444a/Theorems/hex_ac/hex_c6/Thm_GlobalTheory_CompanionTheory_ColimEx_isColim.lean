-- Prove2me | Theorems.hex_ac.hex_c6.Thm_GlobalTheory_CompanionTheory_ColimEx_isColim
-- name    : GlobalTheory.CompanionTheory.ColimEx.isColim
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:24:46.411007+00:00
-- url     : https://prove2.me/theorems/acc6a451-0529-5a78-88f0-dca4500e5e7a
-- title:
--   Colim Ex: is Colim
-- statement:
--   The Colim Ex construction uses the is Colim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DirectedSystemTrR.lean#L72-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DirectedSystemTrR.lean#L72-L91

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_dc.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectedSystemTrR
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColimEx
variable {A : Type} [CommRing A] {G : ℕ → Type} [∀ n, CommRing (G n)] [∀ n, Algebra A (G n)]
  (f : ∀ n, G n →ₐ[A] G (n + 1))

theorem GlobalTheory.CompanionTheory.ColimEx.isColim : IsColim f (ι f) := by sorry
