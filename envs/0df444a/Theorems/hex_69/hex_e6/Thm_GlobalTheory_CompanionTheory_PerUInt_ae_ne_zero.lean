-- Prove2me | Theorems.hex_69.hex_e6.Thm_GlobalTheory_CompanionTheory_PerUInt_ae_ne_zero
-- name    : GlobalTheory.CompanionTheory.PerUInt.ae_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:53.927478+00:00
-- url     : https://prove2.me/theorems/69e69f9f-7e05-563b-9622-007ac8a52dad
-- title:
--   Per UInt: ae ne zero
-- statement:
--   The Per UInt construction uses the ae ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodUnipotentSecondPart.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodUnipotentSecondPart.lean#L81-L85

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_56.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRealWhittakerInverse
import Definitions.hex_d2.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableUnipotentFourierIntegral
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_0e.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegralBoundOfParts
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
import Definitions.hex_82.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwoByTwoMajorantIntegrable
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStA
import Definitions.hex_95.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultIntegralPowerBoundStatement
import Definitions.hex_a3.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightedDoubleIntegralBoundStatement
import Definitions.hex_d6.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableRadialCutoffWeightStatement
import Definitions.hex_31.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodIntegrandMajorantStatement
import Definitions.hex_83.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentSecondPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Ad3 Ad3.LR Ad3.LR.C Ad3.LR.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUInt

theorem GlobalTheory.CompanionTheory.PerUInt.ae_ne_zero : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 ∧ p.2 ≠ 0 := by sorry
