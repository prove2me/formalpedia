-- Prove2me | Theorems.hex_d8.hex_6e.Thm_GlobalTheory_CompanionTheory_PerUC_GaInt_ga_integrable
-- name    : GlobalTheory.CompanionTheory.PerUC.GaInt.ga_integrable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:03:36.621827+00:00
-- url     : https://prove2.me/theorems/d86e7152-b6b7-5b52-b594-8de86e65cd30
-- title:
--   Ga Int: ga integrable
-- statement:
--   The Ga Int construction uses the ga integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantTorusLtTop.lean#L100-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralMajorantTorusLtTop.lean#L100-L131

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_8f.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNeg
import Definitions.hex_1e.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantTorusLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUC GlobalTheory.CompanionTheory.PerUC.GaInt

theorem GlobalTheory.CompanionTheory.PerUC.GaInt.ga_integrable : ∀ σ : ℝ, 0 < σ → σ < 1 → Measurable (GlobalTheory.CompanionTheory.PerUC.ga σ 4) ∧
    (∀ h, 0 ≤ GlobalTheory.CompanionTheory.PerUC.ga σ 4 h) ∧
    ∫⁻ h : Ad3.K.LC.M22, ENNReal.ofReal (GlobalTheory.CompanionTheory.PerUC.ga σ 4 h) < ⊤ := by sorry
