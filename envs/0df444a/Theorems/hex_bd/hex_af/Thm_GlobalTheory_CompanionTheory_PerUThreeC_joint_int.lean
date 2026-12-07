-- Prove2me | Theorems.hex_bd.hex_af.Thm_GlobalTheory_CompanionTheory_PerUThreeC_joint_int
-- name    : GlobalTheory.CompanionTheory.PerUThreeC.joint_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:52:50.482815+00:00
-- url     : https://prove2.me/theorems/bdaf0f76-6a7e-5037-96c2-1438ac2c72e1
-- title:
--   Per UThree C: joint int
-- statement:
--   The Per UThree C construction uses the joint int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionPeriodUnipotentThird.lean#L556-L569
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionPeriodUnipotentThird.lean#L556-L569

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_f9.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SliceMapTemperate
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex
import Definitions.hex_da.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionPeriodUnipotentThird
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUThreeC
variable {A : (Fin 2 → ℂ) → ℂ} {C : ℝ} {W : ℂ → ℂ}

theorem GlobalTheory.CompanionTheory.PerUThreeC.joint_int (hA : StronglyMeasurable A) (hb : ∀ a b : ℂ, ‖A ![a, b]‖ ≤ C * (dd a ^ 2 * dd b ^ 2))
    (hWm : AEStronglyMeasurable W volume) (hW : Integrable fun w => ‖W w‖ * dd w ^ 2) :
    Integrable (fun p : ℂ × ℂ => W p.2 * A ![p.1, p.2]) := by sorry
