-- Prove2me | Theorems.hex_98.hex_67.Thm_GlobalTheory_T_differentialOperatorDepth_le_dividedPowerContent
-- name    : GlobalTheory.T.differentialOperatorDepth_le_dividedPowerContent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:06:52.629896+00:00
-- url     : https://prove2.me/theorems/9867da92-7fcd-4b52-b486-ee619691936f
-- title:
--   T: differential Operator Depth le divided Power Content
-- statement:
--   The T construction uses the differential Operator Depth le divided Power Content property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentialOperatorDepthLeDividedPowerContentStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentialOperatorDepthLeDividedPowerContentStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthLeDividedPowerContent
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_95.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthLeDividedPowerContentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.differentialOperatorDepth_le_dividedPowerContent : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (κ : Type) [Fintype κ] [DecidableEq κ] (d n : κ → ℕ) (G : ∀ b, LogFGL v (d b)) (u : ∀ b, Fin (n b) → Fin (d b) → C) (P : MvPolynomial (Σ b, Fin (n b)) C) (D : ℕ), P.IsHomogeneous D → (∀ b, IsSatFrame v (u b)) → depth G (ι := fun b => Fin (n b)) u P ≤ content v P := by sorry
