-- Prove2me | Theorems.hex_82.hex_cf.Thm_GlobalTheory_CompanionTheory_GodementFE_TInt_dd_le_rpow
-- name    : GlobalTheory.CompanionTheory.GodementFE.TInt.dd_le_rpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:36.869611+00:00
-- url     : https://prove2.me/theorems/82cf9f96-b56b-58cc-ba09-2fde78087caf
-- title:
--   TInt: dd le rpow
-- statement:
--   The TInt construction uses the dd le rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralDecayProductLeRatioPow.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralDecayProductLeRatioPow.lean#L12-L28

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_5b.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPow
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
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.TInt

theorem GlobalTheory.CompanionTheory.GodementFE.TInt.dd_le_rpow (e : ℝ) (h0 : 0 ≤ e) (h2 : e ≤ 2) (x : ℂ) (hx : x ≠ 0) :
    dd x ≤ ‖x‖ ^ (-e) := by sorry
