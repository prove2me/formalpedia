-- Prove2me | Theorems.hex_9d.hex_a6.Thm_GlobalTheory_CompanionTheory_HAbsC_det_weyl_mul_inv
-- name    : GlobalTheory.CompanionTheory.HAbsC.det_weyl_mul_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:27.569172+00:00
-- url     : https://prove2.me/theorems/9da6f862-e12e-5317-b357-29dceb500069
-- title:
--   HAbs C: det weyl mul inv
-- statement:
--   The HAbs C construction uses the det weyl mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteHIntegralComplex.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteHIntegralComplex.lean#L113-L116

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_9a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteHIntegralComplex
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
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HAbsC

theorem GlobalTheory.CompanionTheory.HAbsC.det_weyl_mul_inv (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : K.det ≠ 0) :
    (w2 * K⁻¹).det = K.det⁻¹ := by sorry
