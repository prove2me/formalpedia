-- Prove2me | Theorems.hex_a2.hex_f4.Thm_GlobalTheory_CompanionTheory_ConeHaar_cone_int
-- name    : GlobalTheory.CompanionTheory.ConeHaar.cone_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:02:14.267654+00:00
-- url     : https://prove2.me/theorems/a2f44ab6-ecf4-59ed-ba6d-34da2c3f93c6
-- title:
--   Cone Haar: cone int
-- statement:
--   The Cone Haar construction uses the cone int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeStructure.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositiveConeStructure.lean#L42-L43

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_b6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceSingleMulSingle
import Definitions.hex_9d.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtTwistHomotopyKernel
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_31.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeIsOpenStatement
import Definitions.hex_87.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCholeskyFactorStatement
import Definitions.hex_64.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceActionDeterminantStatement
import Definitions.hex_8a.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureCongruenceInvariantStatement
import Definitions.hex_c7.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureLocallyFiniteStatement
import Definitions.hex_25.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureDensityFormulaStatement
import Definitions.hex_c3.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupDisintegrationStatement
import Definitions.hex_27.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeHaar
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ConeHaar.cone_int (n : ℕ) (f : (Fin n × Fin n → ℝ) → ℂ) :
    ∫ v, f v ∂(coneMeas n) = ∫ v in cone n, f v * ((hOf v).det ^ n)⁻¹ := by sorry
