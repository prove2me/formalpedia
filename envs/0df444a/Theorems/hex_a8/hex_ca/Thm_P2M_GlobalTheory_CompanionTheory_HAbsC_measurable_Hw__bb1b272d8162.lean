-- Prove2me | Theorems.hex_a8.hex_ca.Thm_P2M_GlobalTheory_CompanionTheory_HAbsC_measurable_Hw__bb1b272d8162
-- name    : P2M_GlobalTheory_CompanionTheory_HAbsC_measurable_Hw__bb1b272d8162
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:52:02.675026+00:00
-- url     : https://prove2.me/theorems/a8ca8e50-b3ea-5e5e-88e2-e40e397ac36d
-- title:
--   P2 M Global Theory Companion Theory HAbs C measurable Hw  bb1b272d8162: P2 M Global Theory Companion Theory HAbs C measurable Hw  bb1b272d8162
-- statement:
--   The P2 M Global Theory Companion Theory HAbs C measurable Hw  bb1b272d8162 construction uses the P2 M Global Theory Companion Theory HAbs C measurable Hw  bb1b272d8162 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteHIntegralComplex.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteHIntegralComplex.lean#L103-L111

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

theorem P2M_GlobalTheory_CompanionTheory_HAbsC_measurable_Hw__bb1b272d8162 (k : ℕ) (n : ℤ) (s : ℂ) (f : SchwartzMap (Fin 2 → ℂ) ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) :
    AEStronglyMeasurable (fun v : ℂ => W2 k f (d2 (-v) * g) * ph (-n) v *
      ((‖v‖ ^ 2 : ℝ) : ℂ) ^ (-1 / 2 - s)) volume := by sorry

alias «GlobalTheory».«CompanionTheory».«HAbsC».«measurable_Hw'» := P2M_GlobalTheory_CompanionTheory_HAbsC_measurable_Hw__bb1b272d8162
