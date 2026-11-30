-- Prove2me | Theorems.hex_cf.hex_2d.Thm_GlobalTheory_CompanionTheory_DomGLVal_dom_core
-- name    : GlobalTheory.CompanionTheory.DomGLVal.dom_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:14:09.520603+00:00
-- url     : https://prove2.me/theorems/cf2deb62-8015-57f1-bc5f-da504b914535
-- title:
--   Dom GLVal: dom core
-- statement:
--   The Dom GLVal construction uses the dom core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L341-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L341-L378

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
variable (D : CassData (GL (Fin n) L))

theorem GlobalTheory.CompanionTheory.DomGLVal.dom_core (hJ : D.J = IwGL L n) (hN : ∀ g, g ∈ D.N ↔ IsUniM g) (hNm : ∀ g, g ∈ D.Nm ↔ IsLowUniM g)
    (hT : ∀ g, g ∈ D.T ↔ IsDiagM g) (τ : GL (Fin n) L) (hτ : τ ∈ D.T)
    (hmono : ∀ i j : Fin n, i ≤ j → ordL ((τ : Matrix (Fin n) (Fin n) L) j j) ≤
      ordL ((τ : Matrix (Fin n) (Fin n) L) i i)) :
    (∀ x ∈ D.J ⊓ D.N, τ * x * τ⁻¹ ∈ D.J ⊓ D.N) ∧ (∀ x ∈ D.J ⊓ D.Nm, τ⁻¹ * x * τ ∈ D.J ⊓ D.Nm) ∧
      ∀ x ∈ D.J ⊓ D.T, τ * x * τ⁻¹ ∈ D.J ⊓ D.T ∧ τ⁻¹ * x * τ ∈ D.J ⊓ D.T := by sorry
