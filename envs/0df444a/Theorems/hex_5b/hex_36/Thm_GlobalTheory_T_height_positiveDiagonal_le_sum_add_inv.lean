-- Prove2me | Theorems.hex_5b.hex_36.Thm_GlobalTheory_T_height_positiveDiagonal_le_sum_add_inv
-- name    : GlobalTheory.T.height_positiveDiagonal_le_sum_add_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:46:56.943849+00:00
-- url     : https://prove2.me/theorems/5b3602fa-73ab-5381-aace-0cd8444127d5
-- title:
--   T: height positive Diagonal le sum add inv
-- statement:
--   The T construction uses the height positive Diagonal le sum add inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightPositiveDiagonalLeSumAddInvStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightPositiveDiagonalLeSumAddInvStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightPositiveDiagonalLeSumAddInv
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_4c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightPositiveDiagonalLeSumAddInvStatement
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.height_positiveDiagonal_le_sum_add_inv : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (r : Fin a → ℝ) (d : GL (Fin a) (Cinf E)), (∀ i, 0 < r i) → d.val = Matrix.diagonal (fun i => fun _ => (r i : ℂ)) → height d ≤ 1 + ∑ i, r i + ∑ i, (r i)⁻¹ := by sorry
