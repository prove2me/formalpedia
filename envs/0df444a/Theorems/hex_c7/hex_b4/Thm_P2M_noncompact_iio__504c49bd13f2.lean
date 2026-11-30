-- Prove2me | Theorems.hex_c7.hex_b4.Thm_P2M_noncompact_iio__504c49bd13f2
-- name    : P2M_noncompact_iio__504c49bd13f2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:37:20.956785+00:00
-- url     : https://prove2.me/theorems/c7b4cbba-4dab-4324-bf26-04192a5e557e
-- title:
--   P2 M noncompact iio  504c49bd13f2: P2 M noncompact iio  504c49bd13f2
-- statement:
--   The P2 M noncompact iio  504c49bd13f2 construction uses the P2 M noncompact iio  504c49bd13f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean#L48-L73
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean#L48-L73

import Mathlib
import Definitions.hex_76.hex_45.Def_OneMfld_FiniteIntervalCharts
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
import Definitions.hex_29.hex_1a.Def_OneMfld_Compactness
set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]

theorem P2M_noncompact_iio__504c49bd13f2 (x : NNReal) (hx : 0 < x) : NoncompactSpace (Set.Iio x) := by sorry

alias «noncompact_iio'» := P2M_noncompact_iio__504c49bd13f2
