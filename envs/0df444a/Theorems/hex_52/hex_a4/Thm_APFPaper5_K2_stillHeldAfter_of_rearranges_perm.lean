-- Prove2me | Theorems.hex_52.hex_a4.Thm_APFPaper5_K2_stillHeldAfter_of_rearranges_perm
-- name    : APFPaper5.K2.stillHeldAfter_of_rearranges_perm
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-22T16:06:21.07696+00:00
-- url     : https://prove2.me/theorems/52a4914a-bced-4d71-9a40-0e00b69056f6
-- title:
--   stillHeldAfter of rearranges perm
-- statement:
--   Scope and conditions: Identity and composition preserve IsHold. With the complete list and every combination of readings held, a hold leaves every combination available; a rearrangement leaving all combinations available has an injective index map. Preserving the ledger additionally assumes a symmetric table and a faithful nonnegative diagonal. NothingDrawn and the reading conclusions do not supply an executable word, raw-state inverse, or physical identification of this hold predicate.
--
--   Exact source statement:
--
--   theorem stillHeldAfter_of_rearranges_perm {X : Type uX} {D : Type uD} (reads : D → X → Bool)
--       (h : X → X) (sigma : Equiv.Perm D) (flip : D → Bool)
--       (r : RearrangesFamily reads id h (sigma : D → D) flip)
--       (hall : APFB02.EveryCombinationHeld reads) : APFB02.StillHeldAfter reads h
--
--   Source parameters:
--
--   universe uI uX uD
--   variable {ι : Type uI}
--   variable [Fintype ι]
-- source:
--   ['Theorems.Thm_APFPaper5_K2_hold_as_defined:180; USB pullbacks v58 batch B; SHA-256 6e82637a94bacb0c916dc97d59cf5372b7d8e3e65518f925ad3b71d60d94e855']

import Definitions.hex_b0.hex_2c.Def_APFPaper5_K2_Hold
import Definitions.hex_f1.hex_ac.Def_APFB02_EachTakesBothSides
import Definitions.hex_a7.hex_e1.Def_APFB02_HoldOnDistinctions
import Theorems.hex_be.hex_1f.Thm_APFPaper5_K2_rearrangesFamily_id
import Theorems.hex_71.hex_ba.Thm_APFPaper5_K2_rearrangesFamily_comp
import Theorems.hex_7d.hex_f5.Thm_APFPaper5_K2_nothingDrawn_of_rearranges
import Theorems.hex_87.hex_56.Thm_APFPaper5_K2_exists_rearranges_of_nothingDrawn
import Theorems.hex_c9.hex_4d.Thm_APFPaper5_K2_heldAfter_id
import Theorems.hex_fe.hex_88.Thm_APFPaper5_K2_heldAfter_comp
import Theorems.hex_97.hex_2a.Thm_APFPaper5_K2_heldAfter_add
import Theorems.hex_5a.hex_fb.Thm_APFPaper5_K2_heldAfter_smul
import Theorems.hex_7f.hex_7c.Thm_APFPaper5_K2_heldAfter_markClass
import Theorems.hex_22.hex_ee.Thm_APFPaper5_K2_holdScore_id
import Theorems.hex_11.hex_47.Thm_APFPaper5_K2_holdScore_marks
import Theorems.hex_72.hex_f8.Thm_APFPaper5_K2_holdScore_isBilinear
import Theorems.hex_fd.hex_3e.Thm_APFPaper5_K2_holdScore_eq_sum
import Theorems.hex_c0.hex_08.Thm_APFPaper5_K2_reverse_is_inverse_of_keeps
import Theorems.hex_95.hex_fb.Thm_APFPaper5_K2_keeps_of_reverse_is_inverse
import Theorems.hex_c0.hex_0d.Thm_APFPaper5_K2_reverse_is_inverse_iff_keeps
import Theorems.hex_00.hex_c5.Thm_APFPaper5_K2_tableForm_heldAfter_of_keeps
import Theorems.hex_ba.hex_09.Thm_APFPaper5_K2_ends_reversed_of_keeps
import Theorems.hex_bb.hex_e9.Thm_APFPaper5_K2_keepsTable_diag
import Theorems.hex_09.hex_ae.Thm_APFPaper5_K2_not_keepsTable_of_diag_ne
import Theorems.hex_b4.hex_96.Thm_APFPaper5_K2_holdScoreNull_iff_tables
import Theorems.hex_ba.hex_f5.Thm_APFPaper5_K2_source_hold_score_marks
import Theorems.hex_eb.hex_97.Thm_APFPaper5_K2_source_hold_ends_reversed
import Definitions.hex_d7.hex_7d.Def_APFPaper5_K2_holds_keep_table_Vocabulary
import Theorems.hex_06.hex_7b.Thm_APFPaper5_K2_keepsTable_id
import Theorems.hex_87.hex_45.Thm_APFPaper5_K2_keepsTable_comp
import Theorems.hex_00.hex_e6.Thm_APFPaper5_K2_keepsTable_symm
import Theorems.hex_1c.hex_fb.Thm_APFPaper5_K2_hold_keeps_cost
import Theorems.hex_a9.hex_ba.Thm_APFPaper5_K2_holdScoreNull_before
import Theorems.hex_e6.hex_02.Thm_APFPaper5_K2_holdScoreNull_after_of_keeps
import Theorems.hex_1f.hex_31.Thm_APFPaper5_K2_holdScoreNull_reverse_of_keeps
import Theorems.hex_c0.hex_37.Thm_APFPaper5_K2_hold_keeping_table_package
import Theorems.hex_22.hex_23.Thm_APFPaper5_K2_source_counted_hold_package
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
set_option autoImplicit false
universe apfNative_uX apfNative_uD

theorem APFPaper5.K2.stillHeldAfter_of_rearranges_perm :
∀ {X : Type apfNative_uX} {D : Type apfNative_uD} (reads : D → X → Bool) (h : X → X)
  (sigma : Equiv.Perm.{apfNative_uD + 1} D) (flip : D → Bool)
  (r :
    @APFPaper5.K2.RearrangesFamily.{apfNative_uD, apfNative_uX, apfNative_uD} D X D reads (@id.{apfNative_uD + 1} D) h
      (@DFunLike.coe.{apfNative_uD + 1, apfNative_uD + 1, apfNative_uD + 1} (Equiv.Perm.{apfNative_uD + 1} D) D
        (fun (x : D) => D)
        (@EquivLike.toFunLike.{apfNative_uD + 1, apfNative_uD + 1, apfNative_uD + 1} (Equiv.Perm.{apfNative_uD + 1} D) D
          D (@Equiv.instEquivLike.{apfNative_uD + 1, apfNative_uD + 1} D D))
        sigma)
      flip)
  (hall : @APFB02.EveryCombinationHeld.{apfNative_uX, apfNative_uD} X D reads),
  @APFB02.StillHeldAfter.{apfNative_uX, apfNative_uD} X D reads h := by sorry
