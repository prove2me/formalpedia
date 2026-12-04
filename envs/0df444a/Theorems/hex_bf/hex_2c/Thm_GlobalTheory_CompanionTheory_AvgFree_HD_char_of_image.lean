-- Prove2me | Theorems.hex_bf.hex_2c.Thm_GlobalTheory_CompanionTheory_AvgFree_HD_char_of_image
-- name    : GlobalTheory.CompanionTheory.AvgFree.HD.char_of_image
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:04:31.343717+00:00
-- url     : https://prove2.me/theorems/bf2ca51f-4c4e-5f87-b627-aea514c0021d
-- title:
--   HD: char of image
-- statement:
--   The HD construction uses the char of image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnit.lean#L25-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnit.lean#L25-L42

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
import Definitions.hex_3d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingMeasureByUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.HD
open PI.IwaMeasEx.MH GlobalTheory.CompanionTheory.SW
variable {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
  [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]

theorem GlobalTheory.CompanionTheory.AvgFree.HD.char_of_image (μ : Measure A) [μ.IsAddHaarMeasure] (φ : A ≃ₜ+ A) (θ : ℝ≥0)
    (h : ∀ Y : Set A, μ (φ '' Y) = θ * μ Y) : addEquivAddHaarChar φ = θ := by sorry
