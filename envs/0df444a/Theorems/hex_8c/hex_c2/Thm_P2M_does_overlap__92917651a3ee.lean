-- Prove2me | Theorems.hex_8c.hex_c2.Thm_P2M_does_overlap__92917651a3ee
-- name    : P2M_does_overlap__92917651a3ee
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:06.645479+00:00
-- url     : https://prove2.me/theorems/8cc22603-a385-4d5f-849a-73a0568ad01e
-- title:
--   P2 M does overlap  92917651a3ee: P2 M does overlap  92917651a3ee
-- statement:
--   The P2 M does overlap  92917651a3ee construction uses the P2 M does overlap  92917651a3ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Charts.lean#L35-L36
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Charts.lean#L35-L36

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_b4.hex_cd.Def_OneMfld_Charts
set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]

theorem P2M_does_overlap__92917651a3ee (U : Set α) (V : Set α) (hu : ¬ U ⊆ V)
  : (U \ V).Nonempty := by sorry

alias «does_overlap'» := P2M_does_overlap__92917651a3ee
