-- Prove2me | Theorems.hex_d6.hex_99.Thm_GlobalTheory_CompanionTheory_PerUC_rr_swp
-- name    : GlobalTheory.CompanionTheory.PerUC.rr_swp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:15.225546+00:00
-- url     : https://prove2.me/theorems/d699f938-8256-54b6-a0d4-fdfa7c6c9bfb
-- title:
--   Per UC: rr swp
-- statement:
--   The Per UC construction uses the rr swp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionPeriodUnipotentSecond.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionPeriodUnipotentSecond.lean#L121-L122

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

theorem GlobalTheory.CompanionTheory.PerUC.rr_swp (h : M22) : rr (GlobalTheory.CompanionTheory.MajC.swp h) = rr h := by sorry
