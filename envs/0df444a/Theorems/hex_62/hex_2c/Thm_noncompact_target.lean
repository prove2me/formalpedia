-- Prove2me | Theorems.hex_62.hex_2c.Thm_noncompact_target
-- name    : noncompact_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:37:35.95277+00:00
-- url     : https://prove2.me/theorems/622c7127-051a-451c-aef0-59abff94f20a
-- title:
--   noncompact target: noncompact target
-- statement:
--   The noncompact target construction uses the noncompact target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean#L79-L96
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean#L79-L96

import Mathlib
import Definitions.hex_76.hex_45.Def_OneMfld_FiniteIntervalCharts
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
import Definitions.hex_29.hex_1a.Def_OneMfld_Compactness
set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]

theorem noncompact_target (ht : FinitelyIntervalChartedSpace M) (z : M) (a : OpenPartialHomeomorph M NNReal) (ha : a ∈ ht.atlas) (hz : z ∈ a.source) : ¬ CompactSpace (a.target) := by sorry
