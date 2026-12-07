-- Prove2me | Theorems.hex_af.hex_f1.Thm_GlobalTheory_CompanionTheory_LCDer_ellc_apply
-- name    : GlobalTheory.CompanionTheory.LCDer.ellc_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:17.593486+00:00
-- url     : https://prove2.me/theorems/aff16f03-3037-5ea6-bc6e-37fd70dc991d
-- title:
--   LCDer: ellc apply
-- statement:
--   The LCDer construction uses the ellc apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixMulApply.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixMulApply.lean#L58-L59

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

theorem GlobalTheory.CompanionTheory.LCDer.ellc_apply (M : complexMatrix3) (i j : Fin 3) (m : complexMatrix3) :
    ellc M i j m = (starRingEnd ℂ) (((Matrix.of M)⁻¹ * Matrix.of m) i j) := by sorry
