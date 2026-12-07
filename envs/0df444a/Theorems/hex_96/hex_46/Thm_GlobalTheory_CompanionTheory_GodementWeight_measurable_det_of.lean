-- Prove2me | Theorems.hex_96.hex_46.Thm_GlobalTheory_CompanionTheory_GodementWeight_measurable_det_of
-- name    : GlobalTheory.CompanionTheory.GodementWeight.measurable_det_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:45.715978+00:00
-- url     : https://prove2.me/theorems/964676b3-68f9-5ca3-9396-4eae45b4d61c
-- title:
--   Godement Weight: measurable det of
-- statement:
--   The Godement Weight construction uses the measurable det of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealWhittakerInverse.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealWhittakerInverse.lean#L12-L14

import Mathlib
import Definitions.hex_ac.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_StSmooth
import Definitions.hex_56.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealWhittakerInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementWeight
open Ad3.LR

theorem GlobalTheory.CompanionTheory.GodementWeight.measurable_det_of : Measurable (fun h : M22 => (Matrix.of h).det) := by sorry
