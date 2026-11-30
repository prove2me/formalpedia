-- Prove2me | Theorems.hex_a2.hex_53.Thm_GlobalTheory_CompanionTheory_DomGLVal_exists_pow_mul_le
-- name    : GlobalTheory.CompanionTheory.DomGLVal.exists_pow_mul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:14:02.865067+00:00
-- url     : https://prove2.me/theorems/a253c2be-641e-5e20-9710-ee2b4372147c
-- title:
--   Dom GLVal: exists pow mul le
-- statement:
--   The Dom GLVal construction uses the exists pow mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L173-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L173-L181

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

theorem GlobalTheory.CompanionTheory.DomGLVal.exists_pow_mul_le (y : WithZero (Multiplicative ℤ)) : ∃ m₀ : ℕ, ∀ m ≥ m₀, cc ^ m * y ≤ 1 := by sorry
