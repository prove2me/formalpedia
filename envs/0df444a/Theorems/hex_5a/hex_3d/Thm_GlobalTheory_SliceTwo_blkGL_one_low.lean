-- Prove2me | Theorems.hex_5a.hex_3d.Thm_GlobalTheory_SliceTwo_blkGL_one_low
-- name    : GlobalTheory.SliceTwo.blkGL_one_low
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:58:59.163208+00:00
-- url     : https://prove2.me/theorems/5a3d3957-fefe-5731-b641-641e75f84f35
-- title:
--   Slice Two: blk GL one low
-- statement:
--   The Slice Two construction uses the blk GL one low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceContinuousInvariant.lean#L168-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceContinuousInvariant.lean#L168-L172

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_51.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceContinuousInvariant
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
open GlobalTheory GlobalTheory.SliceTwo
open GlobalTheory.LeviGA
variable {R : Type} [CommRing R] {a r : ℕ}

theorem GlobalTheory.SliceTwo.blkGL_one_low (hr : r ≤ a) (l : GL (Fin (a - r)) R) (i j : Fin a) (hi : r ≤ (i : ℕ)) (hj : (j : ℕ) < r) :
    (blkGL hr (1, l) : Matrix (Fin a) (Fin a) R) i j = 0 := by sorry
