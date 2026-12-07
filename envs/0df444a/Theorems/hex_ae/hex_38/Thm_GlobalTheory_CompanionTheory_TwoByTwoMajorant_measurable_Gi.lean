-- Prove2me | Theorems.hex_ae.hex_38.Thm_GlobalTheory_CompanionTheory_TwoByTwoMajorant_measurable_Gi
-- name    : GlobalTheory.CompanionTheory.TwoByTwoMajorant.measurable_Gi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:18.730794+00:00
-- url     : https://prove2.me/theorems/ae38b988-52fc-5fd5-9bf5-1c168ce594d8
-- title:
--   Two By Two Majorant: measurable Gi
-- statement:
--   The Two By Two Majorant construction uses the measurable Gi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoByTwoMajorantIntegrable.lean#L176-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoByTwoMajorantIntegrable.lean#L176-L180

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_82.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoByTwoMajorantIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwoByTwoMajorant

theorem GlobalTheory.CompanionTheory.TwoByTwoMajorant.measurable_Gi (σ : ℝ) : Measurable (Gi σ) := by sorry
