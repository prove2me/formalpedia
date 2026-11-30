-- Prove2me | Theorems.hex_a2.hex_6e.Thm_Sendov_sum_map_one_sub_re
-- name    : Sendov.sum_map_one_sub_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:59:10.933487+00:00
-- url     : https://prove2.me/theorems/a26e3c37-3758-4fd9-926a-446c2ac47363
-- title:
--   Sendov: sum map one sub re
-- statement:
--   The Sendov construction uses the sum map one sub re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Boundary.lean#L137-L144
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Boundary.lean#L137-L144

import Definitions.hex_80.hex_f2.Def_Sendov_Counterexample_Factor
import Definitions.hex_8a.hex_68.Def_Sendov_Counterexample_Identities
import Definitions.hex_d4.hex_bd.Def_Sendov_Analytic_Jsum
import Definitions.hex_35.hex_86.Def_Sendov_Boundary
set_option autoImplicit false
open Sendov
open Polynomial

theorem Sendov.sum_map_one_sub_re (s : Multiset ℂ) :
    (s.map (fun v => 1 - v.re)).sum = (s.card : ℝ) - (s.map (fun v => v.re)).sum := by sorry
