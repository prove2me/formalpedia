-- Prove2me | Theorems.hex_6d.hex_37.Thm_overlap_symm
-- name    : overlap_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:30:56.567312+00:00
-- url     : https://prove2.me/theorems/6d374e79-e9b4-59bb-bd61-93cc19b19630
-- title:
--   overlap symm: overlap symm
-- statement:
--   The overlap symm construction uses the overlap symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Charts.lean#L46-L52
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Charts.lean#L46-L52

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_b4.hex_cd.Def_OneMfld_Charts
set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]

theorem overlap_symm {U : Set α} {V : Set α} (h : Overlap U V) : Overlap V U := by sorry
