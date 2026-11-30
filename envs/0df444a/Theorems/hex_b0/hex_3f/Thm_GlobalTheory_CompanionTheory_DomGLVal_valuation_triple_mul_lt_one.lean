-- Prove2me | Theorems.hex_b0.hex_3f.Thm_GlobalTheory_CompanionTheory_DomGLVal_valuation_triple_mul_lt_one
-- name    : GlobalTheory.CompanionTheory.DomGLVal.valuation_triple_mul_lt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:14:10.007549+00:00
-- url     : https://prove2.me/theorems/b03f3ddf-7c12-536e-adc7-ab50925742c7
-- title:
--   Dom GLVal: valuation triple mul lt one
-- statement:
--   The Dom GLVal construction uses the valuation triple mul lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L253-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L253-L256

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

theorem GlobalTheory.CompanionTheory.DomGLVal.valuation_triple_mul_lt_one {x y z : L} (h1 : Valued.v x * Valued.v z ≤ 1) (h2 : Valued.v y < 1) :
    Valued.v (x * y * z) < 1 := by sorry
