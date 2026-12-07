-- Prove2me | Theorems.hex_93.hex_84.Thm_GlobalTheory_CompanionTheory_MajC_TInt_measurable_kern
-- name    : GlobalTheory.CompanionTheory.MajC.TInt.measurable_kern
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:46.925266+00:00
-- url     : https://prove2.me/theorems/938485f2-a471-58c5-be34-4f356bc4ab6b
-- title:
--   TInt: measurable kern
-- statement:
--   The TInt construction uses the measurable kern property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralUnitPowDecayLe.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralUnitPowDecayLe.lean#L57-L59

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_1b.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitPowDecayLe
import Theorems.hex_e0.hex_e1.Thm_GlobalTheory_CompanionTheory_MajGm_measurable_kern

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC GlobalTheory.CompanionTheory.MajC.TInt
open Ad3.K Ad3.K.LC Ad3.K.LC.B GlobalTheory.CompanionTheory.TateC

theorem GlobalTheory.CompanionTheory.MajC.TInt.measurable_kern (s T : ℝ) : Measurable (kern s T) := by sorry
