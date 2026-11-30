-- Prove2me | Theorems.hex_7e.hex_ef.Thm_NUS_exists_configuration_of_proper
-- name    : NUS.exists_configuration_of_proper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:44:13.932678+00:00
-- url     : https://prove2.me/theorems/7eeff623-a2b2-54c4-82de-3a2fab045157
-- title:
--   NUS: exists configuration of proper
-- statement:
--   A proper departure is exactly a common-cut configuration: its label is outside
--   the support of its two-element type.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L441-L455
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L441-L455

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.exists_configuration_of_proper {V : Type*} [DecidableEq V]
    {i j : V} {ν : Multiset V} (h : IsProperDeparture i j ν) :
    ∃ a b : V, ∃ c : Configuration V, ν = {a, b} ∧ c.j = j ∧ c.τ = s(a, b) := by sorry
