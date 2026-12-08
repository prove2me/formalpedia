-- Prove2me | Theorems.hex_67.hex_dd.Thm_GlobalTheory_SliceTwo_Growth_norm_toL_blkGL_one_le
-- name    : GlobalTheory.SliceTwo.Growth.norm_toL_blkGL_one_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T04:27:25.931334+00:00
-- url     : https://prove2.me/theorems/67dd4abe-07a4-502d-8e72-f12380c5022b
-- title:
--   Growth: norm to L blk GL one le
-- statement:
--   The Growth construction uses the norm to L blk GL one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceLeviModerateGrowth.lean#L32-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceLeviModerateGrowth.lean#L32-L52

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
import Definitions.hex_b2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowth
import Definitions.hex_2a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceLeviModerateGrowth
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

theorem GlobalTheory.SliceTwo.Growth.norm_toL_blkGL_one_le {a r : ℕ} (hr : r ≤ a) (y : GL (Fin (a - r)) (Cinf E)) :
    ‖toL (blkGL hr (1, y)).val‖ ≤ 1 + ‖toL y.val‖ := by sorry
