-- Prove2me | Theorems.hex_65.hex_cf.Thm_GlobalTheory_SliceTwo_Growth_height_mul_right_le
-- name    : GlobalTheory.SliceTwo.Growth.height_mul_right_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T04:25:21.878327+00:00
-- url     : https://prove2.me/theorems/65cf8674-1eaf-5c06-85f4-c6a72c78fd53
-- title:
--   Growth: height mul right le
-- statement:
--   The Growth construction uses the height mul right le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceLeviModerateGrowth.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceLeviModerateGrowth.lean#L23-L28

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
import Definitions.hex_b2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowth
import Definitions.hex_2a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceLeviModerateGrowth
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.LeviGA
open GlobalTheory GlobalTheory.SliceTwo GlobalTheory.SliceTwo.Growth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [IsTotallyComplex E]

theorem GlobalTheory.SliceTwo.Growth.height_mul_right_le {a : ℕ} (c : GL (Fin a) (Cinf E)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, height (y * c) ≤ B * height y := by sorry
