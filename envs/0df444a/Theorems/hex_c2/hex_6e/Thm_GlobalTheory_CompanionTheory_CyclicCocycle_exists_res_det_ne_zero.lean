-- Prove2me | Theorems.hex_c2.hex_6e.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_exists_res_det_ne_zero
-- name    : GlobalTheory.CompanionTheory.CyclicCocycle.exists_res_det_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:16:40.057059+00:00
-- url     : https://prove2.me/theorems/c26e379c-f012-5283-9477-d9f7dfcc6248
-- title:
--   Cyclic Cocycle: exists res det ne zero
-- statement:
--   The Cyclic Cocycle construction uses the exists res det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L164-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L164-L203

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

theorem GlobalTheory.CompanionTheory.CyclicCocycle.exists_res_det_ne_zero [FiniteDimensional k E] [IsGalois k E] [Infinite k]
    (σ : E ≃ₐ[k] E) (hgen : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) (u : GL (Fin n) E) :
    ∃ s : E, (res σ (Module.finrank k E) u s).det ≠ 0 := by sorry
