-- Prove2me | Theorems.hex_ba.hex_66.Thm_SquareMaximality_IsRectHull_tau_translate_to_origin
-- name    : SquareMaximality.IsRectHull.tau_translate_to_origin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:00:53.583872+00:00
-- url     : https://prove2.me/theorems/ba6686de-adcb-54cb-9fad-d7522c3658c8
-- title:
--   Is Rect Hull: tau translate to origin
-- statement:
--   Normalizing a hull leaves its spanning-tree count unchanged.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Normalization.lean#L92-L96
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Normalization.lean#L92-L96

import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.IsRectHull.tau_translate_to_origin
    {S : Finset Point} {a b : ℤ} {r s : ℕ}
    (_hHull : IsRectHull S a b r s) :
    tau (translateFinset (-a) (-b) S) = tau S := by sorry
