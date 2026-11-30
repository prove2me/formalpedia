-- Prove2me | Theorems.hex_a2.hex_c4.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_cocycle
-- name    : GlobalTheory.CompanionTheory.CyclicCocycle.cocycle
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:16:55.151643+00:00
-- url     : https://prove2.me/theorems/a2c466a1-49b3-4df1-b6ec-dd13daec6ccc
-- title:
--   Cyclic Cocycle: cocycle
-- statement:
--   The Cyclic Cocycle construction uses the cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L205-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L205-L252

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

theorem GlobalTheory.CompanionTheory.CyclicCocycle.cocycle [FiniteDimensional k E] [IsGalois k E] [Infinite k]
    (σ : E ≃ₐ[k] E) (hgen : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ)
    (γ : GL (Fin n) k) (u : GL (Fin n) E)
    (hu : ∃ p : E[X], (u : Matrix (Fin n) (Fin n) E) =
      aeval ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) p)
    (hN : normGL σ u = 1) :
    ∃ x : GL (Fin n) E,
      (∃ q : E[X], (x : Matrix (Fin n) (Fin n) E) =
        aeval ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) q) ∧
      u = x⁻¹ * sigmaGL σ x := by sorry
