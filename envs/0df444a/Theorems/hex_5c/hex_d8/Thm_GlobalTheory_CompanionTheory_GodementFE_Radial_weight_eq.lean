-- Prove2me | Theorems.hex_5c.hex_d8.Thm_GlobalTheory_CompanionTheory_GodementFE_Radial_weight_eq
-- name    : GlobalTheory.CompanionTheory.GodementFE.Radial.weight_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:32.640148+00:00
-- url     : https://prove2.me/theorems/5cd8a3b5-f13d-5399-add7-571a097143a7
-- title:
--   Radial: weight eq
-- statement:
--   The Radial construction uses the weight eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableUnitNormPowDecay.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableUnitNormPowDecay.lean#L10-L18

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_75.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableUnitNormPowDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.Radial

theorem GlobalTheory.CompanionTheory.GodementFE.Radial.weight_eq (σ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ ^ (2 * (σ / 2) - 2) * dd z + ‖z‖ ^ (2 * ((σ + 1) / 2) - 2) * dd z =
      (‖z‖ ^ 2)⁻¹ * (‖z‖ ^ σ * dd z + ‖z‖ ^ (σ + 1) * dd z) := by sorry
