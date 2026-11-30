-- Prove2me | Theorems.hex_9d.hex_0a.Thm_noncompact_ioo
-- name    : noncompact_ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:37:27.965504+00:00
-- url     : https://prove2.me/theorems/9d0af792-16c0-4fa9-b094-e7c2b4f62dba
-- title:
--   noncompact ioo: noncompact ioo
-- statement:
--   The noncompact ioo construction uses the noncompact ioo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean#L44-L46
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean#L44-L46

import Mathlib
import Definitions.hex_76.hex_45.Def_OneMfld_FiniteIntervalCharts
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
import Definitions.hex_29.hex_1a.Def_OneMfld_Compactness
set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]

theorem noncompact_ioo (x y : NNReal) (hxy : x < y) : ¬ CompactSpace (Set.Ioo x y) := by sorry
