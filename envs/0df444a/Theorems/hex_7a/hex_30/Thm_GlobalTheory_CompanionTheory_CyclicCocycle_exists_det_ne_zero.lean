-- Prove2me | Theorems.hex_7a.hex_30.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_exists_det_ne_zero
-- name    : GlobalTheory.CompanionTheory.CyclicCocycle.exists_det_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:16:38.388653+00:00
-- url     : https://prove2.me/theorems/7a304484-77b3-5775-8244-9283b126465e
-- title:
--   Cyclic Cocycle: exists det ne zero
-- statement:
--   The Cyclic Cocycle construction uses the exists det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L20-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L20-L44

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicCocycle

theorem GlobalTheory.CompanionTheory.CyclicCocycle.exists_det_ne_zero {k E : Type*} [Field k] [Field E] [Algebra k E] [Infinite k]
    {m n : ℕ} (y : Fin m → Matrix (Fin n) (Fin n) E) (a : Fin m → E)
    (h : (∑ j, a j • y j).det ≠ 0) :
    ∃ t : Fin m → k, (∑ j, algebraMap k E (t j) • y j).det ≠ 0 := by sorry
