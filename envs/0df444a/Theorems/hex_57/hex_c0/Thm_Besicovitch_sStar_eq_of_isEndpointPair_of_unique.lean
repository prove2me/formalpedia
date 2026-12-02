-- Prove2me | Theorems.hex_57.hex_c0.Thm_Besicovitch_sStar_eq_of_isEndpointPair_of_unique
-- name    : Besicovitch.sStar_eq_of_isEndpointPair_of_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:02.43544+00:00
-- url     : https://prove2.me/theorems/57c0a0aa-2184-55e3-a2cd-b01940baec28
-- title:
--   Besicovitch: s Star eq of is Endpoint Pair of unique
-- statement:
--   A uniquely isolated endpoint pair identifies `sStar` exactly.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L264-L266
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean#L264-L266

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.sStar_eq_of_isEndpointPair_of_unique {c B : ℝ} (h : IsEndpointPair c B)
    (h_unique : ∀ ⦃c' B' : ℝ⦄, IsEndpointPair c' B' → c' = c) : sStar = c / 2 := by sorry
