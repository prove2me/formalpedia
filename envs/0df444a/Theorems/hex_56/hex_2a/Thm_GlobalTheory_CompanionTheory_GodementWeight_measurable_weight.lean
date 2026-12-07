-- Prove2me | Theorems.hex_56.hex_2a.Thm_GlobalTheory_CompanionTheory_GodementWeight_measurable_weight
-- name    : GlobalTheory.CompanionTheory.GodementWeight.measurable_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:59.513978+00:00
-- url     : https://prove2.me/theorems/562a5ad1-a6cd-57ba-8d78-8ed6e3b1fc1d
-- title:
--   Godement Weight: measurable weight
-- statement:
--   The Godement Weight construction uses the measurable weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealWhittakerInverse.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableRealWhittakerInverse.lean#L54-L58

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

theorem GlobalTheory.CompanionTheory.GodementWeight.measurable_weight (k : ℕ) :
    Measurable (fun h : M22 => Wm k (Matrix.of h)⁻¹ * sg (Matrix.of h).det *
      ((|(Matrix.of h).det| ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) := by sorry
