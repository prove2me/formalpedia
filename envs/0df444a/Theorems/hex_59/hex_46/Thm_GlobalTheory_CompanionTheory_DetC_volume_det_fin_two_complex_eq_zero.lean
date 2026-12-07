-- Prove2me | Theorems.hex_59.hex_46.Thm_GlobalTheory_CompanionTheory_DetC_volume_det_fin_two_complex_eq_zero
-- name    : GlobalTheory.CompanionTheory.DetC.volume_det_fin_two_complex_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:32.333991+00:00
-- url     : https://prove2.me/theorems/594607d1-7556-51eb-947a-5a709292443e
-- title:
--   Det C: volume det fin two complex eq zero
-- statement:
--   The Det C construction uses the volume det fin two complex eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VolumeSingularMatricesZero.lean#L7-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VolumeSingularMatricesZero.lean#L7-L47

import Mathlib
import Definitions.hex_cd.hex_e8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_StSmooth
import Definitions.hex_9a.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolumeSingularMatricesZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DetC

theorem GlobalTheory.CompanionTheory.DetC.volume_det_fin_two_complex_eq_zero :
    volume {h : Ad3.K.LC.M22 | (Matrix.of h).det = 0} = 0 := by sorry
