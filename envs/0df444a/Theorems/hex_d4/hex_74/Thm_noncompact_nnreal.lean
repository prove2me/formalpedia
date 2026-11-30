-- Prove2me | Theorems.hex_d4.hex_74.Thm_noncompact_nnreal
-- name    : noncompact_nnreal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:36:56.375874+00:00
-- url     : https://prove2.me/theorems/d474a969-0c8a-57e0-a7ed-ab899bf5633a
-- title:
--   noncompact nnreal: noncompact nnreal
-- statement:
--   The noncompact nnreal construction uses the noncompact nnreal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean#L15-L17
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean#L15-L17

import Mathlib
import Definitions.hex_76.hex_45.Def_OneMfld_FiniteIntervalCharts
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
import Definitions.hex_29.hex_1a.Def_OneMfld_Compactness
set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]

theorem noncompact_nnreal : NoncompactSpace NNReal := by sorry
