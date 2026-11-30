-- Prove2me | Theorems.hex_4f.hex_49.Thm_GlobalTheory_CompanionTheory_TfLoc_Descent_pow_mem_int
-- name    : GlobalTheory.CompanionTheory.TfLoc.Descent.pow_mem_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:17:45.964334+00:00
-- url     : https://prove2.me/theorems/4f49f3e8-199e-48ec-8144-7f5d5cef4272
-- title:
--   Descent: pow mem int
-- statement:
--   The Descent construction uses the pow mem int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeThirdProperty.lean#L109-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeThirdProperty.lean#L109-L116

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_53.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedExtensionIntegralBasis
import Definitions.hex_44.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeThirdProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TfLoc GlobalTheory.CompanionTheory.TfLoc.Descent
variable {k E : Type*} [Field k] [Field E] [Algebra k E]

theorem GlobalTheory.CompanionTheory.TfLoc.Descent.pow_mem_int [ValuativeRel E] (σ : E ≃ₐ[k] E) (hint : ∀ x ∈ intO E, σ x ∈ intO E) (j : ℕ) :
    ∀ x ∈ intO E, (σ ^ j) x ∈ intO E := by sorry
