-- Prove2me | Theorems.hex_cc.hex_0e.Thm_Sendov_B52_53_pev_Nmomc
-- name    : Sendov.B52_53.pev_Nmomc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:25:59.710502+00:00
-- url     : https://prove2.me/theorems/cc0e4d79-f936-587f-8370-ccaefc96b81e
-- title:
--   B52 53: pev Nmomc
-- statement:
--   The B52 53 construction uses the pev Nmomc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree52_53.lean#L63-L77
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/Degree52_53.lean#L63-L77

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_3b.hex_93.Def_Sendov_FiniteRange_Degree52_53
set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B52_53

theorem Sendov.B52_53.pev_Nmomc (α : ℝ) :
    pev Nmomc α = pev (wsum Lc 0 (qrow (gg0 52) (gg1 52) (gg2 52) 24)) α := by sorry
