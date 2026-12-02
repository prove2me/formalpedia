-- Prove2me | Theorems.hex_49.hex_b4.Thm_GlobalTheory_T_depth_nonneg_integral_operator_integral_vectors
-- name    : GlobalTheory.T.depth_nonneg_integral_operator_integral_vectors
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:07:07.136903+00:00
-- url     : https://prove2.me/theorems/49b4b103-c427-4b46-a7a3-16a56c2fe0e0
-- title:
--   T: depth nonneg integral operator integral vectors
-- statement:
--   The T construction uses the depth nonneg integral operator integral vectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthNonnegIntegralOperatorIntegralVectorsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthNonnegIntegralOperatorIntegralVectorsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectorsStatement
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

theorem GlobalTheory.T.depth_nonneg_integral_operator_integral_vectors : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (G : ∀ b, LogFGL v (d b)) (ι : κ → Type) [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)] (u : ∀ b, ι b → Fin (d b) → C) (P : MvPolynomial (Σ b, ι b) C), (∀ b a e, IsIntV v (u b a e)) → (∀ α, IsIntV v (P.coeff α)) → 0 ≤ depth G u P := by sorry
