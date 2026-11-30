-- Prove2me | Theorems.hex_8c.hex_06.Thm_noncompact_iio
-- name    : noncompact_iio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:37:36.973328+00:00
-- url     : https://prove2.me/theorems/8c068911-cc12-49b8-a3a2-ff271d326ba9
-- title:
--   noncompact iio: noncompact iio
-- statement:
--   The noncompact iio construction uses the noncompact iio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean#L75-L77
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean#L75-L77

import Mathlib
import Definitions.hex_76.hex_45.Def_OneMfld_FiniteIntervalCharts
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
import Definitions.hex_29.hex_1a.Def_OneMfld_Compactness
set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]

theorem noncompact_iio (x : NNReal) (hx : 0 < x) : ¬ CompactSpace (Set.Iio x) := by sorry
