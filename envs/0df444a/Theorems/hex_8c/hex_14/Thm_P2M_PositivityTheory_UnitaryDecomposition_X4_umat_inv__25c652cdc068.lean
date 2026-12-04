-- Prove2me | Theorems.hex_8c.hex_14.Thm_P2M_PositivityTheory_UnitaryDecomposition_X4_umat_inv__25c652cdc068
-- name    : P2M_PositivityTheory_UnitaryDecomposition_X4_umat_inv__25c652cdc068
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:47:01.239249+00:00
-- url     : https://prove2.me/theorems/8c14ab46-315d-593d-955e-ee3847c337c8
-- title:
--   P2 M Positivity Theory Unitary Decomposition X4 umat inv  25c652cdc068: P2 M Positivity Theory Unitary Decomposition X4 umat inv  25c652cdc068
-- statement:
--   The P2 M Positivity Theory Unitary Decomposition X4 umat inv  25c652cdc068 construction uses the P2 M Positivity Theory Unitary Decomposition X4 umat inv  25c652cdc068 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IsFdAbs.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/HilbertSchmidtTraces/IsFdAbs.lean#L21-L25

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

theorem P2M_PositivityTheory_UnitaryDecomposition_X4_umat_inv__25c652cdc068 {m : ℕ} {ε : Fin m → Bool} (g : UJ ε) : umat g⁻¹ = Jm ε * (umat g)ᴴ * Jm ε := by sorry

alias «PositivityTheory».«UnitaryDecomposition».«X4».«umat_inv'» := P2M_PositivityTheory_UnitaryDecomposition_X4_umat_inv__25c652cdc068
