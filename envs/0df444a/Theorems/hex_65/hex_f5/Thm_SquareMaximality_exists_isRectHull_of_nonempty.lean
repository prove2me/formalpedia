-- Prove2me | Theorems.hex_65.hex_f5.Thm_SquareMaximality_exists_isRectHull_of_nonempty
-- name    : SquareMaximality.exists_isRectHull_of_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:40.920219+00:00
-- url     : https://prove2.me/theorems/65f564cb-9ee7-5782-8aaa-812af8cc9f7b
-- title:
--   Square Maximality: exists is Rect Hull of nonempty
-- statement:
--   Every nonempty finite set of lattice points has a rectangular hull.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Hull.lean#L31-L105
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Hull.lean#L31-L105

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.exists_isRectHull_of_nonempty
    (S : Finset Point) (hS : S.Nonempty) :
    ∃ a b : ℤ, ∃ r s : ℕ, IsRectHull S a b r s := by sorry
