-- Prove2me | Theorems.hex_c9.hex_7b.Thm_Scott1980_Neighborhood_Exercise722_denote_catSigmaSigma
-- name    : Scott1980.Neighborhood.Exercise722.denote_catSigmaSigma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:00.825185+00:00
-- url     : https://prove2.me/theorems/c97bb615-fe6a-4986-8a0d-64599448490b
-- title:
--   Exercise722: denote cat Sigma Sigma
-- statement:
--   **`denote` is far from injective: `Σ · Σ = Σ`.** A nontrivial language identity (with distinct
--   syntax), so relation (i) `Xₙ∩Xₘ = X_k` is *not* syntactic equality of codes — it is genuine
--   regular-language equivalence, the whole difficulty of the exercise.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L251-L254
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L251-L254

import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722

theorem Scott1980.Neighborhood.Exercise722.denote_catSigmaSigma : denote (.cat .sigma .sigma) = denote .sigma := by sorry
