-- Prove2me | Theorems.hex_5c.hex_8d.Thm_GlobalTheory_CompanionTheory_TwoByTwoMajorant_integrable_Gi
-- name    : GlobalTheory.CompanionTheory.TwoByTwoMajorant.integrable_Gi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:36.491482+00:00
-- url     : https://prove2.me/theorems/5c8d72f5-b85b-5cab-8b87-fe8413dd1e25
-- title:
--   Two By Two Majorant: integrable Gi
-- statement:
--   The Two By Two Majorant construction uses the integrable Gi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoByTwoMajorantIntegrable.lean#L252-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwoByTwoMajorantIntegrable.lean#L252-L255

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

theorem GlobalTheory.CompanionTheory.TwoByTwoMajorant.integrable_Gi {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : Integrable (Gi σ) := by sorry
