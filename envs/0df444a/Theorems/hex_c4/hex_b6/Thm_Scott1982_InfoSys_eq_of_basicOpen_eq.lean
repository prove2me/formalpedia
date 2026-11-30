-- Prove2me | Theorems.hex_c4.hex_b6.Thm_Scott1982_InfoSys_eq_of_basicOpen_eq
-- name    : Scott1982.InfoSys.eq_of_basicOpen_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:18:36.923619+00:00
-- url     : https://prove2.me/theorems/c4b6394a-baff-5e78-81b0-aa55d6683bcf
-- title:
--   Info Sys: eq of basic Open eq
-- statement:
--   **T₀:** elements with the same basic-open neighborhoods are equal.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid46.lean#L52-L68
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid46.lean#L52-L68

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Definitions.hex_8c.hex_03.Def_Scott1982_Factoid45
import Definitions.hex_71.hex_f4.Def_Scott1982_Factoid46
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem Scott1982.InfoSys.eq_of_basicOpen_eq (A : InfoSys α) {x y : A.Element}
    (h : ∀ u : Finset α, x ∈ A.basicOpen u ↔ y ∈ A.basicOpen u) : x = y := by sorry
