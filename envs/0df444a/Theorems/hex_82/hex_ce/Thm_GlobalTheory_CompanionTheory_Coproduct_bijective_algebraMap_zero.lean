-- Prove2me | Theorems.hex_82.hex_ce.Thm_GlobalTheory_CompanionTheory_Coproduct_bijective_algebraMap_zero
-- name    : GlobalTheory.CompanionTheory.Coproduct.bijective_algebraMap_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:24:30.981701+00:00
-- url     : https://prove2.me/theorems/82ceed44-8b2e-5b71-a50f-f42bbeef5330
-- title:
--   Coproduct: bijective algebra Map zero
-- statement:
--   The Coproduct construction uses the bijective algebra Map zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BijectiveAlgebraMapZero.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BijectiveAlgebraMapZero.lean#L8-L19

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_9b.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveAlgebraMapZero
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Coproduct

theorem GlobalTheory.CompanionTheory.Coproduct.bijective_algebraMap_zero {A B K : Type} [CommRing A] [CommRing B] [CommRing K]
    [Algebra A B] [Algebra A K] {ι : Fin 0 → (B →ₐ[A] K)} (h : IsWP ι) :
    Function.Bijective (algebraMap A K) := by sorry
