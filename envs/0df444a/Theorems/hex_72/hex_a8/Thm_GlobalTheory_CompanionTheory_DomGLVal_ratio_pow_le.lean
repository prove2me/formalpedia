-- Prove2me | Theorems.hex_72.hex_a8.Thm_GlobalTheory_CompanionTheory_DomGLVal_ratio_pow_le
-- name    : GlobalTheory.CompanionTheory.DomGLVal.ratio_pow_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:14:10.218084+00:00
-- url     : https://prove2.me/theorems/72a80603-8497-5891-bcf0-6635ab4164e4
-- title:
--   Dom GLVal: ratio pow le
-- statement:
--   The Dom GLVal construction uses the ratio pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L265-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L265-L271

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

theorem GlobalTheory.CompanionTheory.DomGLVal.ratio_pow_le {a b : L} (ha : a ≠ 0) (h : Valued.v b ≤ cc * Valued.v a) (m : ℕ) :
    Valued.v (b ^ m) * Valued.v (a ^ m)⁻¹ ≤ cc ^ m := by sorry
