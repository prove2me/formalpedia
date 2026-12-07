-- Prove2me | Theorems.hex_b6.hex_a9.Thm_GlobalTheory_CompanionTheory_PerUC_eta_entries
-- name    : GlobalTheory.CompanionTheory.PerUC.eta_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:22.16858+00:00
-- url     : https://prove2.me/theorems/b6a9797a-4013-56e6-a159-5c71bea2dfea
-- title:
--   Per UC: eta entries
-- statement:
--   The Per UC construction uses the eta entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionPeriodUnipotentSecond.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionPeriodUnipotentSecond.lean#L63-L65

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_2d.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitPowDecayLeStatement
import Definitions.hex_2f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableWhittakerInnerQuotientInvStatement
import Definitions.hex_c5.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantTorusLtTopStatement
import Definitions.hex_8d.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeConstMulTorusStatement
import Definitions.hex_44.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionPeriodUnipotentSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUC

theorem GlobalTheory.CompanionTheory.PerUC.eta_entries (h : M22) : eta h 0 = (Matrix.of h).det⁻¹ * (-h 1 0) ∧
    eta h 1 = (Matrix.of h).det⁻¹ * h 0 0 := by sorry
