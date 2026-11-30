-- Prove2me | Theorems.hex_60.hex_43.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_cMat_succ
-- name    : GlobalTheory.CompanionTheory.CyclicCocycle.cMat_succ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:16:49.027412+00:00
-- url     : https://prove2.me/theorems/6043ae73-8f2c-4715-bcd7-beec41eb520a
-- title:
--   Cyclic Cocycle: c Mat succ
-- statement:
--   The Cyclic Cocycle construction uses the c Mat succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L135-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L135-L140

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
variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.CyclicCocycle.cMat_succ (σ : E ≃ₐ[k] E) (u : GL (Fin n) E) (i : ℕ) :
    (u : Matrix (Fin n) (Fin n) E) * (cMat σ u i).map σ = cMat σ u (i + 1) := by sorry
