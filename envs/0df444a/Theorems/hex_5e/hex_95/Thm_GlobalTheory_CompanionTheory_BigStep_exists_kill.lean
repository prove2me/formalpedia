-- Prove2me | Theorems.hex_5e.hex_95.Thm_GlobalTheory_CompanionTheory_BigStep_exists_kill
-- name    : GlobalTheory.CompanionTheory.BigStep.exists_kill
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:53:19.95813+00:00
-- url     : https://prove2.me/theorems/5e9574c6-8eab-5791-a0d0-2a3e41b0f51e
-- title:
--   Big Step: exists kill
-- statement:
--   The Big Step construction uses the exists kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsKill.lean#L19-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsKill.lean#L19-L46

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_9c.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneTmulMemRangeIff
import Definitions.hex_e0.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPQ
import Definitions.hex_61.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PqLift
import Definitions.hex_ab.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobeniusPowerSolutionLift
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectFrobeniusRootSolution
import Definitions.hex_61.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsKill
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BigStep

theorem GlobalTheory.CompanionTheory.BigStep.exists_kill (p : ℕ) {A : Type} [CommRing A] (r : ℕ → A)
    {𝓔 : Set (Set (MvPolynomial (Fin 3) A))}
    (hfin : ∀ J : Set (Set (MvPolynomial (Fin 3) A)), J.Finite → J ⊆ 𝓔 →
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B), Pf p B ∧ Cov p r B ∧
        ∀ E ∈ J, Pt (algebraMap A B) E)
    (F : Finset (MvPolynomial (𝓔 × Fin 3) A)) (hF : (F : Set _) ⊆ gens 𝓔) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B), Pf p B ∧ Cov p r B ∧
      ∃ τ : MvPolynomial (𝓔 × Fin 3) A →ₐ[A] B, ∀ g ∈ F, τ g = 0 := by sorry
