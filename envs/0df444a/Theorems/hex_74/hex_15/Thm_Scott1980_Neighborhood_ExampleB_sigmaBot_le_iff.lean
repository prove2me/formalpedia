-- Prove2me | Theorems.hex_74.hex_15.Thm_Scott1980_Neighborhood_ExampleB_sigmaBot_le_iff
-- name    : Scott1980.Neighborhood.ExampleB.sigmaBot_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:49:11.660488+00:00
-- url     : https://prove2.me/theorems/741525ff-7cfa-4831-bfb2-7f0d0b3f7d70
-- title:
--   Example B: sigma Bot le iff
-- statement:
--   **Factoid (Scott 1981, PRG-19).** "`σ₀⊥ ⊆ σ₁⊥` if and only if `σ₀` is an *initial segment* of
--   the sequence `σ₁`." The approximation order on finite elements is exactly the prefix order:
--   `σ₀⊥ ⊑ σ₁⊥ ↔ σ₀ <+: σ₁`. (Via `principal_le_iff` — reversal — composed with `cone_subset_cone` —
--   reversal again — which cancel to give the prefix order directly.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L177-L179
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L177-L179

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.ExampleB.sigmaBot_le_iff (σ₀ σ₁ : Str) :
    sigmaBot σ₀ ≤ sigmaBot σ₁ ↔ σ₀ <+: σ₁ := by sorry
