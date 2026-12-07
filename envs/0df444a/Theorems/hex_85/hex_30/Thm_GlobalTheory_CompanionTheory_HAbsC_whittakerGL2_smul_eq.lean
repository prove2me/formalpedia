-- Prove2me | Theorems.hex_85.hex_30.Thm_GlobalTheory_CompanionTheory_HAbsC_whittakerGL2_smul_eq
-- name    : GlobalTheory.CompanionTheory.HAbsC.whittakerGL2_smul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:41.340543+00:00
-- url     : https://prove2.me/theorems/8530006b-63dc-52ac-a1e8-5f0c77845f5c
-- title:
--   HAbs C: whittaker GL2 smul eq
-- statement:
--   The HAbs C construction uses the whittaker GL2 smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteHIntegralComplex.lean#L43-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteHIntegralComplex.lean#L43-L77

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

theorem GlobalTheory.CompanionTheory.HAbsC.whittakerGL2_smul_eq (k : ℕ) (f : (Fin 2 → ℂ) → ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) {c : ℂ} (hc : c ≠ 0) :
    W2 k f (c • M) = W2 k f M := by sorry
