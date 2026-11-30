-- Prove2me | Theorems.hex_b3.hex_24.Thm_P2M_GlobalTheory_CompanionTheory_ColimEx___tr_66f03147af24
-- name    : P2M_GlobalTheory_CompanionTheory_ColimEx___tr_66f03147af24
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:30.671937+00:00
-- url     : https://prove2.me/theorems/b3242eae-bacb-5cca-b06b-677a238a9f54
-- title:
--   P2 M Global Theory Companion Theory Colim Ex   tr 66f03147af24: P2 M Global Theory Companion Theory Colim Ex   tr 66f03147af24
-- statement:
--   The P2 M Global Theory Companion Theory Colim Ex   tr 66f03147af24 construction uses the P2 M Global Theory Companion Theory Colim Ex   tr 66f03147af24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DirectedSystemTrR.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DirectedSystemTrR.lean#L69-L70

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

theorem P2M_GlobalTheory_CompanionTheory_ColimEx___tr_66f03147af24 (n k : ℕ) (x : G n) : ι f (n + k) (tr f n k x) = ι f n x := by sorry

alias «GlobalTheory».«CompanionTheory».«ColimEx».«ι_tr» := P2M_GlobalTheory_CompanionTheory_ColimEx___tr_66f03147af24
