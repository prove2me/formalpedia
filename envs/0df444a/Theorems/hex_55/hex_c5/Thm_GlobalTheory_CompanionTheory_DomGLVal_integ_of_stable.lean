-- Prove2me | Theorems.hex_55.hex_c5.Thm_GlobalTheory_CompanionTheory_DomGLVal_integ_of_stable
-- name    : GlobalTheory.CompanionTheory.DomGLVal.integ_of_stable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:55:42.829626+00:00
-- url     : https://prove2.me/theorems/55c5dada-3a6d-5276-9315-353831c4ef75
-- title:
--   Dom GLVal: integ of stable
-- statement:
--   The Dom GLVal construction uses the integ of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L41-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L41-L58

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

theorem GlobalTheory.CompanionTheory.DomGLVal.integ_of_stable {g : GL (Fin n) L}
    (h : ∀ k : ℕ, k ≤ n → ∀ x ∈ latK L n k, (g : Matrix (Fin n) (Fin n) L).mulVec x ∈ latK L n k) : Integ g := by sorry
