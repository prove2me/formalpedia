-- Prove2me | Theorems.hex_54.hex_a9.Thm_GlobalTheory_PrinTwo_BallCover_finite_image
-- name    : GlobalTheory.PrinTwo.BallCover.finite_image
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:52:51.363743+00:00
-- url     : https://prove2.me/theorems/54a996c6-26a3-4e28-93fb-a2e94f9e9d04
-- title:
--   Ball Cover: finite image
-- statement:
--   The Ball Cover construction uses the finite image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BallIndicatorSmallerBallsSum.lean#L40-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BallIndicatorSmallerBallsSum.lean#L40-L60

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_34.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallIndicatorSmallerBallsSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.BallCover
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.BallCover.finite_image (r : kˣ) (γ : ValueGroupWithZero k) :
    ((QuotientAddGroup.mk : k → k ⧸ ballGrp r) '' {x | valuation k x ≤ γ}).Finite := by sorry
