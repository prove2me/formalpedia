-- Prove2me | Theorems.hex_c2.hex_5d.Thm_Besicovitch_half_lt_sStar_and_sStar_lt_one
-- name    : Besicovitch.half_lt_sStar_and_sStar_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:58:10.718438+00:00
-- url     : https://prove2.me/theorems/c25da423-a30b-516e-b60b-35c9fc98df23
-- title:
--   Besicovitch: half lt s Star and s Star lt one
-- statement:
--   Existence of an endpoint pair gives the elementary bounds used later.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L247-L250
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L247-L250

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.half_lt_sStar_and_sStar_lt_one (h : ∃ c B : ℝ, IsEndpointPair c B) :
    1 / 2 < sStar ∧ sStar < 1 := by sorry
