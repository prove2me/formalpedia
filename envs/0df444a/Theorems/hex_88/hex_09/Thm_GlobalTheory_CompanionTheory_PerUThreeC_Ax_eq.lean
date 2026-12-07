-- Prove2me | Theorems.hex_88.hex_09.Thm_GlobalTheory_CompanionTheory_PerUThreeC_Ax_eq
-- name    : GlobalTheory.CompanionTheory.PerUThreeC.Ax_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:44.022497+00:00
-- url     : https://prove2.me/theorems/8809d926-c0b7-5f43-a6ab-d9a3a56987b5
-- title:
--   Per UThree C: Ax eq
-- statement:
--   The Per UThree C construction uses the Ax eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionPeriodUnipotentThird.lean#L323-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionPeriodUnipotentThird.lean#L323-L325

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

theorem GlobalTheory.CompanionTheory.PerUThreeC.Ax_eq (k : ℕ) (Ψ : Sw) (h : M22) (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    Ax k Ψ h M x = ph (2 * (k : ℤ) - 2) M.det * ((‖M.det‖ : ℝ) : ℂ) *
      ∫ t : ℂ, ph (4 * (k : ℤ) - 4) t * Gy Ψ h M x t := by sorry
