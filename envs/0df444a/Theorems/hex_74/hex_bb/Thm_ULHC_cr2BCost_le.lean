-- Prove2me | Theorems.hex_74.hex_bb.Thm_ULHC_cr2BCost_le
-- name    : ULHC.cr2BCost_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T04:09:30.310806+00:00
-- url     : https://prove2.me/theorems/74bb5c29-63c9-4eb9-85ec-060be89c8a6c
-- title:
--   ULHC: cr2 BCost le
-- statement:
--   The ULHC construction uses the cr2 BCost le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/CostStrips.lean#L133-L141
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/CostStrips.lean#L133-L141

import Definitions.hex_1b.hex_8c.Def_ULHC_CostConn
import Definitions.hex_3d.hex_0f.Def_ULHC_AlgComplete
import Definitions.hex_6c.hex_ce.Def_ULHC_CostStrips
set_option autoImplicit true
open ULHC
open Finset
variable {V : Finset Pt} {G : Finset Edge}

theorem ULHC.cr2BCost_le (hGV : Inside V G) {b c : StripSpec} (hb1 : 1 ≤ b.n) (hbn : b.n ≤ V.card)
    (hb : ∀ j < b.n, IsCell V (cellJ b.c b.s j)) (hcn : c.n ≤ V.card) :
    cr2BCost V G b c ≤ 270 * (V.card + 1) ^ 2 := by sorry
