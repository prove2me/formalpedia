-- Prove2me | Theorems.hex_b2.hex_06.Thm_GlobalTheory_CompanionTheory_LCDer_Rm_minv
-- name    : GlobalTheory.CompanionTheory.LCDer.Rm_minv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:17.260883+00:00
-- url     : https://prove2.me/theorems/b20688b7-748b-55b7-b7ad-939bfab01489
-- title:
--   LCDer: Rm minv
-- statement:
--   The LCDer construction uses the Rm minv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixMulApply.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixMulApply.lean#L73-L76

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

theorem GlobalTheory.CompanionTheory.LCDer.Rm_minv {M : complexMatrix3} (hM : (Matrix.of M).det ≠ 0) (X : M23) : Rm (minv M) (Rm M X) = X := by sorry
