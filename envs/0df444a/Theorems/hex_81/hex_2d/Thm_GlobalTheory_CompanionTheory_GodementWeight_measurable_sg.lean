-- Prove2me | Theorems.hex_81.hex_2d.Thm_GlobalTheory_CompanionTheory_GodementWeight_measurable_sg
-- name    : GlobalTheory.CompanionTheory.GodementWeight.measurable_sg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:04.022846+00:00
-- url     : https://prove2.me/theorems/812d562d-b6ed-5300-aa12-4b03d8b4fc52
-- title:
--   Godement Weight: measurable sg
-- statement:
--   The Godement Weight construction uses the measurable sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealWhittakerInverse.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealWhittakerInverse.lean#L34-L37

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

theorem GlobalTheory.CompanionTheory.GodementWeight.measurable_sg {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun a => sg (f a)) := by sorry
