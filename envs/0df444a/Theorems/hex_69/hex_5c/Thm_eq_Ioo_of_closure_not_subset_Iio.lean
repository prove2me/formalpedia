-- Prove2me | Theorems.hex_69.hex_5c.Thm_eq_Ioo_of_closure_not_subset_Iio
-- name    : eq_Ioo_of_closure_not_subset_Iio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:23:58.329265+00:00
-- url     : https://prove2.me/theorems/695cf2af-ea86-5dee-b0f2-fb1ffbf862ff
-- title:
--   eq Ioo of closure not subset Iio: eq Ioo of closure not subset Iio
-- statement:
--   A nonempty open connected subset of `Iio v ⊆ ℝ≥0`, other than `Iio v` itself, whose
--   closure is not contained in `Iio v`, is an upper end-segment `Ioo p v`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L181-L227
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L181-L227

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]

theorem eq_Ioo_of_closure_not_subset_Iio {v : NNReal} {A : Set NNReal}
    (hA : A ⊆ Iio v) (hAo : IsOpen A) (hAc : IsConnected A)
    (hAne : A ≠ Iio v)
    (hesc : ¬ closure A ⊆ Iio v) :
    ∃ p, p < v ∧ A = Ioo p v := by sorry
