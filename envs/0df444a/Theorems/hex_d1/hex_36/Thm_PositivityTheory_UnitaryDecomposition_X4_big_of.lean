-- Prove2me | Theorems.hex_d1.hex_36.Thm_PositivityTheory_UnitaryDecomposition_X4_big_of
-- name    : PositivityTheory.UnitaryDecomposition.X4.big_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:43:44.113626+00:00
-- url     : https://prove2.me/theorems/d13678d5-8812-568f-ad7b-7e07723c075f
-- title:
--   X4: big of
-- statement:
--   The X4 construction uses the big of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IntegralGermIndependentOfSystem.lean#L68-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IntegralGermIndependentOfSystem.lean#L68-L187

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
set_option maxHeartbeats 1600000

theorem PositivityTheory.UnitaryDecomposition.X4.big_of (hpw : PwSt) (hg0 : IntegralGermIndependentOfSystem) (hem : EmbSt) : Moment → Analysis → BigProj := by sorry
