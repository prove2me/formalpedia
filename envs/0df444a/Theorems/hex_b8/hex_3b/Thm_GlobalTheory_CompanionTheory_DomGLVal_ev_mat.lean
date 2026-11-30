-- Prove2me | Theorems.hex_b8.hex_3b.Thm_GlobalTheory_CompanionTheory_DomGLVal_ev_mat
-- name    : GlobalTheory.CompanionTheory.DomGLVal.ev_mat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:55:33.054762+00:00
-- url     : https://prove2.me/theorems/b83b8c3c-cd7d-5783-8e20-394d5f654480
-- title:
--   Dom GLVal: ev mat
-- statement:
--   The Dom GLVal construction uses the ev mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L298-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L298-L305

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DomGLVal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
open Filter Topology

theorem GlobalTheory.CompanionTheory.DomGLVal.ev_mat (A : Set (Matrix (Fin n) (Fin n) L)) (hA : A ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) L)) :
    ∀ᶠ m : ℕ in atTop, ∀ M : Matrix (Fin n) (Fin n) L,
      (∀ a b, Valued.v (M a b - (1 : Matrix (Fin n) (Fin n) L) a b) ≤ cc ^ m) → M ∈ A := by sorry
