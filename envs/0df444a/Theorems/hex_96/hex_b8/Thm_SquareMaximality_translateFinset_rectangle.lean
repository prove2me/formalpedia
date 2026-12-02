-- Prove2me | Theorems.hex_96.hex_b8.Thm_SquareMaximality_translateFinset_rectangle
-- name    : SquareMaximality.translateFinset_rectangle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:00:26.89481+00:00
-- url     : https://prove2.me/theorems/96b84711-593f-5e8d-9e28-7774edb94f61
-- title:
--   Square Maximality: translate Finset rectangle
-- statement:
--   Translating a finite lattice rectangle translates its base point and
--   leaves its side lengths unchanged.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Normalization.lean#L18-L37
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Normalization.lean#L18-L37

import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.translateFinset_rectangle (a b c d : ℤ) (r s : ℕ) :
    translateFinset c d (rectangle a b r s) =
      rectangle (a + c) (b + d) r s := by sorry
