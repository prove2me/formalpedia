-- Prove2me | Theorems.hex_94.hex_2b.Thm_GlobalTheory_CompanionTheory_DomGLVal_diag_data
-- name    : GlobalTheory.CompanionTheory.DomGLVal.diag_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:14:03.330898+00:00
-- url     : https://prove2.me/theorems/942b2cd4-fb9e-596d-a5db-688350023ad4
-- title:
--   Dom GLVal: diag data
-- statement:
--   The Dom GLVal construction uses the diag data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L122-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L122-L135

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

theorem GlobalTheory.CompanionTheory.DomGLVal.diag_data {t : GL (Fin n) L} (ht : IsDiagM t) :
    (t : Matrix (Fin n) (Fin n) L) = Matrix.diagonal (fun i => (t : Matrix (Fin n) (Fin n) L) i i) ∧
      ∀ i, (t : Matrix (Fin n) (Fin n) L) i i ≠ 0 := by sorry
