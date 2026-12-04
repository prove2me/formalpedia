-- Prove2me | Theorems.hex_d5.hex_5c.Thm_P2M_PositivityTheory_UnitaryDecomposition_X4_hs_nonneg__90ee1d282d4a
-- name    : P2M_PositivityTheory_UnitaryDecomposition_X4_hs_nonneg__90ee1d282d4a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:47:16.32849+00:00
-- url     : https://prove2.me/theorems/d55c4816-8267-5e3c-8282-a0fb77c86625
-- title:
--   P2 M Positivity Theory Unitary Decomposition X4 hs nonneg  90ee1d282d4a: P2 M Positivity Theory Unitary Decomposition X4 hs nonneg  90ee1d282d4a
-- statement:
--   The P2 M Positivity Theory Unitary Decomposition X4 hs nonneg  90ee1d282d4a construction uses the P2 M Positivity Theory Unitary Decomposition X4 hs nonneg  90ee1d282d4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IsFdAbs.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IsFdAbs.lean#L9-L10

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

theorem P2M_PositivityTheory_UnitaryDecomposition_X4_hs_nonneg__90ee1d282d4a {m : ℕ} (a : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ hs a := by sorry

alias «PositivityTheory».«UnitaryDecomposition».«X4».«hs_nonneg'» := P2M_PositivityTheory_UnitaryDecomposition_X4_hs_nonneg__90ee1d282d4a
