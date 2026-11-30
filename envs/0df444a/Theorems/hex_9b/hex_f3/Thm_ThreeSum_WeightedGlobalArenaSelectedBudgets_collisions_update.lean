-- Prove2me | Theorems.hex_9b.hex_f3.Thm_ThreeSum_WeightedGlobalArenaSelectedBudgets_collisions_update
-- name    : ThreeSum.WeightedGlobalArenaSelectedBudgets.collisions_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T22:42:13.089463+00:00
-- url     : https://prove2.me/theorems/9bf34f64-8cf0-4e49-a547-82171048000c
-- title:
--   Weighted Global Arena Selected Budgets: collisions update
-- statement:
--   Literal append changes the full vector collision count into the genuine
--   conditional collision score.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaSelectedBudgets.lean#L23-L41
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaSelectedBudgets.lean#L23-L41

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_fa.hex_bf.Def_Submission_Weighted_Global_TernaryArenaFamilyBudget
import Definitions.hex_03.hex_c4.Def_Submission_Weighted_Global_TernaryArenaPrefixInitial
import Definitions.hex_b9.hex_9f.Def_Submission_Weighted_Global_TernaryArenaSelectedBudgets
import Theorems.hex_c5.hex_33.Thm_Light_LocalsBut_update
import Theorems.hex_08.hex_0f.Thm_ThreeSum_LightTernaryCountFrontend_row
import Theorems.hex_00.hex_0d.Thm_ThreeSum_LightTernarySourceCountHost_Reads_update
import Theorems.hex_32.hex_39.Thm_ThreeSum_LightWeightedCountFrontend_row
import Theorems.hex_0f.hex_a9.Thm_ThreeSum_LightWeightedSourceCountHost_Reads_update
attribute [local simp] ThreeSum.LightTernaryCountFrontend.row
attribute [local simp] ThreeSum.LightWeightedCountFrontend.row


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaSelectedBudgets
open Finset TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps TernaryCoverLocal
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaSeedData
open WeightedGlobalArenaBudgetExistence WeightedGlobalArenaFamilyBudget
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
variable {p m F N : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]

theorem ThreeSum.WeightedGlobalArenaSelectedBudgets.collisions_update (A : Inputs) (ℓ : E→ₗ[ZMod p] ZMod p)
    (row : ℕ→(Fin (A.J+2)→ZMod p)→ₗ[ZMod p] ZMod p)
    (L : ℕ→ℕ→ℤ) (r n : ℕ) (seed : E×E) :
    collisions A (Function.update row r (TernaryOriginalRowMenu.row (A.J+2) ℓ seed)) L (r+1) n=
      nextCollision A ℓ row L r n seed := by sorry
