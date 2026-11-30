-- Prove2me | Theorems.hex_96.hex_bf.Thm_P2M_noncompact_ioo__074fa00cc2fe
-- name    : P2M_noncompact_ioo__074fa00cc2fe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:37:30.649691+00:00
-- url     : https://prove2.me/theorems/96bf6978-9ecd-4778-89d7-3bf4ce0aacbc
-- title:
--   P2 M noncompact ioo  074fa00cc2fe: P2 M noncompact ioo  074fa00cc2fe
-- statement:
--   The P2 M noncompact ioo  074fa00cc2fe construction uses the P2 M noncompact ioo  074fa00cc2fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean#L19-L42
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Compactness.lean#L19-L42

import Mathlib
import Definitions.hex_76.hex_45.Def_OneMfld_FiniteIntervalCharts
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
import Definitions.hex_29.hex_1a.Def_OneMfld_Compactness
set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]

theorem P2M_noncompact_ioo__074fa00cc2fe (x y : NNReal) (hxy : x < y) : NoncompactSpace (Set.Ioo x y) := by sorry

alias «noncompact_ioo'» := P2M_noncompact_ioo__074fa00cc2fe
