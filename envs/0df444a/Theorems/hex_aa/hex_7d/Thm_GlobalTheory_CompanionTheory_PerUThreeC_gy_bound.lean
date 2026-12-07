-- Prove2me | Theorems.hex_aa.hex_7d.Thm_GlobalTheory_CompanionTheory_PerUThreeC_gy_bound
-- name    : GlobalTheory.CompanionTheory.PerUThreeC.gy_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:53:05.688494+00:00
-- url     : https://prove2.me/theorems/aa7d17df-1031-5b69-a8c2-587f63b474c5
-- title:
--   Per UThree C: gy bound
-- statement:
--   The Per UThree C construction uses the gy bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionPeriodUnipotentThird.lean#L335-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionPeriodUnipotentThird.lean#L335-L369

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

theorem GlobalTheory.CompanionTheory.PerUThreeC.gy_bound (Ψ : Sw) {h : M22} {M : Matrix (Fin 2) (Fin 2) ℂ} (hh : (Matrix.of h).det ≠ 0)
    (hM : M.det ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin 2 → ℂ) (t : ℂ), t ≠ 0 →
      ‖Gy Ψ h M x t‖ ≤ C * ((1 + ‖x‖) ^ (-(5 : ℝ)) * dd t ^ 2) := by sorry
