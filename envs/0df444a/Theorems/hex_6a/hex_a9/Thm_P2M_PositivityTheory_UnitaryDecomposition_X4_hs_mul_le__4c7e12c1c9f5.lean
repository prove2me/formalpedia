-- Prove2me | Theorems.hex_6a.hex_a9.Thm_P2M_PositivityTheory_UnitaryDecomposition_X4_hs_mul_le__4c7e12c1c9f5
-- name    : P2M_PositivityTheory_UnitaryDecomposition_X4_hs_mul_le__4c7e12c1c9f5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:46:56.918995+00:00
-- url     : https://prove2.me/theorems/6aa973da-c22a-544b-bb00-a309d8270bff
-- title:
--   P2 M Positivity Theory Unitary Decomposition X4 hs mul le  4c7e12c1c9f5: P2 M Positivity Theory Unitary Decomposition X4 hs mul le  4c7e12c1c9f5
-- statement:
--   The P2 M Positivity Theory Unitary Decomposition X4 hs mul le  4c7e12c1c9f5 construction uses the P2 M Positivity Theory Unitary Decomposition X4 hs mul le  4c7e12c1c9f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IsFdAbs.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IsFdAbs.lean#L12-L19

import Definitions.hex_64.hex_14.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_Unfold
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_79.hex_e2.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_IsFdAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta GlobalTheory.SmVec GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.X4

theorem P2M_PositivityTheory_UnitaryDecomposition_X4_hs_mul_le__4c7e12c1c9f5 {m : ℕ} (a b : Matrix (Fin m) (Fin m) ℂ) : hs (a * b) ≤ hs a * hs b := by sorry

alias «PositivityTheory».«UnitaryDecomposition».«X4».«hs_mul_le'» := P2M_PositivityTheory_UnitaryDecomposition_X4_hs_mul_le__4c7e12c1c9f5
