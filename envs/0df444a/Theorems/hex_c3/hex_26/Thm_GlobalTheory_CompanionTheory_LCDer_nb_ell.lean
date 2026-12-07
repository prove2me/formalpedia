-- Prove2me | Theorems.hex_c3.hex_26.Thm_GlobalTheory_CompanionTheory_LCDer_nb_ell
-- name    : GlobalTheory.CompanionTheory.LCDer.nb_ell
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:18.175156+00:00
-- url     : https://prove2.me/theorems/c3261b39-9745-5016-ae67-9ac58ab39fb8
-- title:
--   LCDer: nb ell
-- statement:
--   The LCDer construction uses the nb ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixMulApply.lean#L126-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixMulApply.lean#L126-L127

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LCDer

theorem GlobalTheory.CompanionTheory.LCDer.nb_ell {M M' : complexMatrix3} (h : M' ∈ nb M) (i j : Fin 3) : ‖ell M' i j‖ ≤ ‖mul3‖ * (‖minv M‖ + 1) := by sorry
