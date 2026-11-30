-- Prove2me | Theorems.hex_b9.hex_e2.Thm_GlobalTheory_CompanionTheory_TfLoc_Descent_exists_of_fixed
-- name    : GlobalTheory.CompanionTheory.TfLoc.Descent.exists_of_fixed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:06.069801+00:00
-- url     : https://prove2.me/theorems/b9e217e5-b4e6-445b-b0ea-f49cbc75b8b1
-- title:
--   Descent: exists of fixed
-- statement:
--   The Descent construction uses the exists of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeThirdProperty.lean#L82-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeThirdProperty.lean#L82-L95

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

theorem GlobalTheory.CompanionTheory.TfLoc.Descent.exists_of_fixed [FiniteDimensional k E] [IsGalois k E] (σ : E ≃ₐ[k] E)
    (hσ : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) (z : E) (hz : σ z = z) :
    ∃ a : k, algebraMap k E a = z := by sorry
