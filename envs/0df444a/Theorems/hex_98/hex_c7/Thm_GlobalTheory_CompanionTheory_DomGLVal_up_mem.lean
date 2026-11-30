-- Prove2me | Theorems.hex_98.hex_c7.Thm_GlobalTheory_CompanionTheory_DomGLVal_up_mem
-- name    : GlobalTheory.CompanionTheory.DomGLVal.up_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:14:02.90242+00:00
-- url     : https://prove2.me/theorems/98c77914-b1b3-5eed-ad0b-323c7b206d84
-- title:
--   Dom GLVal: up mem
-- statement:
--   The Dom GLVal construction uses the up mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L215-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean#L215-L222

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

theorem GlobalTheory.CompanionTheory.DomGLVal.up_mem {s : GL (Fin n) L} {e : Fin n → L} (he : ∀ i, e i ≠ 0)
    (hs : (s : Matrix (Fin n) (Fin n) L) = Matrix.diagonal e) {g : GL (Fin n) L} (hg : IsUniM g)
    (hg' : IsUniM g⁻¹)
    (h : ∀ i j, i < j → Valued.v (e i * (g : Matrix (Fin n) (Fin n) L) i j * (e j)⁻¹) ≤ 1)
    (h' : ∀ i j, i < j → Valued.v (e i * ((g⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j * (e j)⁻¹) ≤ 1) :
    s * g * s⁻¹ ∈ IwGL L n ∧ IsUniM (s * g * s⁻¹) := by sorry
