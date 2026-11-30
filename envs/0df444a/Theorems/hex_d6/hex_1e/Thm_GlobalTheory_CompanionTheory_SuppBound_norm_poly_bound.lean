-- Prove2me | Theorems.hex_d6.hex_1e.Thm_GlobalTheory_CompanionTheory_SuppBound_norm_poly_bound
-- name    : GlobalTheory.CompanionTheory.SuppBound.norm_poly_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:51.306575+00:00
-- url     : https://prove2.me/theorems/d61e034f-53cc-590d-84b0-923185992675
-- title:
--   Supp Bound: norm poly bound
-- statement:
--   The Supp Bound construction uses the norm poly bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L157-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L157-L161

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

theorem GlobalTheory.CompanionTheory.SuppBound.norm_poly_bound (p : Polynomial ℂ) {g : Matrix (Fin n) (Fin n) ℂ} {b : ℝ} (hb : ‖g‖ ≤ b) :
    ‖∑ i ∈ range (p.natDegree + 1), p.coeff i • g ^ i‖ ≤
      ∑ i ∈ range (p.natDegree + 1), ‖p.coeff i‖ * (‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ * b ^ i) := by sorry
