-- Prove2me | Theorems.hex_6c.hex_ef.Thm_Scott1980_Neighborhood_NeighborhoodSystem_tokenSystem_toToken_bijective
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.tokenSystem_toToken_bijective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:35.79872+00:00
-- url     : https://prove2.me/theorems/6cef18cc-70fb-5bbe-b2e1-f96ad540a38c
-- title:
--   Neighborhood System: token System to Token bijective
-- statement:
--   **Exercise 1.21 — tokens ↔ elements.** `toToken : |𝒟| → |{[X]}|` is a bijection (it is the
--   underlying map of the order-iso `tokenIso`), so a complete system identifies tokens with
--   (partial) elements under a one-one correspondence.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise121.lean#L88-L89
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise121.lean#L88-L89

import Definitions.hex_35.hex_fd.Def_Scott1980_Neighborhood_Theorem110
import Definitions.hex_23.hex_91.Def_Scott1980_Neighborhood_Exercise121
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.tokenSystem_toToken_bijective : Function.Bijective V.toToken := by sorry
