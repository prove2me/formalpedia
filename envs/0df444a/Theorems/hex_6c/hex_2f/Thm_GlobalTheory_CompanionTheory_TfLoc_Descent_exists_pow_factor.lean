-- Prove2me | Theorems.hex_6c.hex_2f.Thm_GlobalTheory_CompanionTheory_TfLoc_Descent_exists_pow_factor
-- name    : GlobalTheory.CompanionTheory.TfLoc.Descent.exists_pow_factor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:17:53.145654+00:00
-- url     : https://prove2.me/theorems/6c2f4451-59b5-4bca-b590-56e5ac3628cd
-- title:
--   Descent: exists pow factor
-- statement:
--   The Descent construction uses the exists pow factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeThirdProperty.lean#L118-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeThirdProperty.lean#L118-L136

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

theorem GlobalTheory.CompanionTheory.TfLoc.Descent.exists_pow_factor [ValuativeRel E] {n : ℕ} (σ : E ≃ₐ[k] E)
    (hint : ∀ x ∈ intO E, σ x ∈ intO E) (G H : Matrix (Fin n) (Fin n) E)
    (hH : ∀ a b, H a b ∈ intO E) (h : G.map σ = G * H) (j : ℕ) :
    ∃ Hj : Matrix (Fin n) (Fin n) E, (∀ a b, Hj a b ∈ intO E) ∧ G.map (σ ^ j) = G * Hj := by sorry
