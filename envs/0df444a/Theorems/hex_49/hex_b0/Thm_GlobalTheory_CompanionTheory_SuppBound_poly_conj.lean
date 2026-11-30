-- Prove2me | Theorems.hex_49.hex_b0.Thm_GlobalTheory_CompanionTheory_SuppBound_poly_conj
-- name    : GlobalTheory.CompanionTheory.SuppBound.poly_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:52.134341+00:00
-- url     : https://prove2.me/theorems/49b032d6-beaa-5c72-b4f2-7245a2701908
-- title:
--   Supp Bound: poly conj
-- statement:
--   The Supp Bound construction uses the poly conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L128-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L128-L143

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}
attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra

theorem GlobalTheory.CompanionTheory.SuppBound.poly_conj {y yi : Matrix (Fin n) (Fin n) ℂ} (h1 : y * yi = 1) (h2 : yi * y = 1)
    (p : Polynomial ℂ) (w : Fin n → ℂ) :
    ∑ i ∈ range (p.natDegree + 1), p.coeff i • (yi * diagonal w * y) ^ i =
      yi * diagonal (fun b => p.eval (w b)) * y := by sorry
