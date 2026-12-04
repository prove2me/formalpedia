-- Prove2me | Theorems.hex_60.hex_64.Thm_GlobalTheory_CompanionTheory_AvgFree_HD_char_total
-- name    : GlobalTheory.CompanionTheory.AvgFree.HD.char_total
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:04:46.635497+00:00
-- url     : https://prove2.me/theorems/606485e2-3235-50fc-b940-b81ad8c61654
-- title:
--   HD: char total
-- statement:
--   The HD construction uses the char total property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnit.lean#L152-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnit.lean#L152-L177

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
variable {R K : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [LocallyCompactSpace R]
  [T2Space R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
  [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K]
  [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

theorem GlobalTheory.CompanionTheory.AvgFree.HD.char_total (r : Rˣ) (s t : Kˣ) (θ : ℝ≥0) (hr : addEquivAddHaarChar (mulE r) = θ)
    (hs : addEquivAddHaarChar (mulE s) = θ) (ht : addEquivAddHaarChar (mulE t) = θ) {n : ℕ} (l : Fin n) :
    addEquivAddHaarChar (prodE (piE fun i => mulE (uU l r i)) (piE fun p => mulE (cU l s t p))) = θ ^ n := by sorry
