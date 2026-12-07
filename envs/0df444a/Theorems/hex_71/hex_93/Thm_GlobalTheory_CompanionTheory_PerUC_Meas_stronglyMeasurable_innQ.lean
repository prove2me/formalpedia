-- Prove2me | Theorems.hex_71.hex_93.Thm_GlobalTheory_CompanionTheory_PerUC_Meas_stronglyMeasurable_innQ
-- name    : GlobalTheory.CompanionTheory.PerUC.Meas.stronglyMeasurable_innQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:42.422291+00:00
-- url     : https://prove2.me/theorems/7193bfc2-f489-5e39-b2f7-e650b1812cf6
-- title:
--   Meas: strongly Measurable inn Q
-- statement:
--   The Meas construction uses the strongly Measurable inn Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableWhittakerInnerQuotientInv.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableWhittakerInnerQuotientInv.lean#L53-L55

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_29.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableWhittakerInnerQuotientInv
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUC GlobalTheory.CompanionTheory.PerUC.Meas

theorem GlobalTheory.CompanionTheory.PerUC.Meas.stronglyMeasurable_innQ (Ψ : Sw) :
    StronglyMeasurable fun p : M22 × ℂ × (Fin 2 → ℂ) => innQ Ψ 1 p.1 p.2.1 p.2.2 := by sorry
