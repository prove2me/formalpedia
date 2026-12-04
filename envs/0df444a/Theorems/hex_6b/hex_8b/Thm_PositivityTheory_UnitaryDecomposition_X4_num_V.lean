-- Prove2me | Theorems.hex_6b.hex_8b.Thm_PositivityTheory_UnitaryDecomposition_X4_num_V
-- name    : PositivityTheory.UnitaryDecomposition.X4.num_V
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:37:02.896559+00:00
-- url     : https://prove2.me/theorems/6b8b17a0-1b99-5a4e-8e95-2121d1deba8a
-- title:
--   X4: num V
-- statement:
--   The X4 construction uses the num V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IntegralGermIndependentOfSystem.lean#L51-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IntegralGermIndependentOfSystem.lean#L51-L65

import Definitions.hex_79.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HeBranching
import Definitions.hex_06.hex_61.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_IntegralGermIndependentOfSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta GlobalTheory.SmVec GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.X4

theorem PositivityTheory.UnitaryDecomposition.X4.num_V {N : ℕ} {B x : ℝ} (hN : 3 ≤ N) (hB : 2 ≤ B) (hx : x = 8 * N * B) :
    (4 * N * (Real.sqrt N + 1) * x ^ (10 * N) / ((100 * N * (B + 1)) ^ 2)⁻¹) ^ (2 * N ^ 2) ≤ x ^ (24 * N ^ 3) := by sorry
