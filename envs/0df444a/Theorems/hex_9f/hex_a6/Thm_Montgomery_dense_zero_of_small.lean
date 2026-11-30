-- Prove2me | Theorems.hex_9f.hex_a6.Thm_Montgomery_dense_zero_of_small
-- name    : Montgomery.dense_zero_of_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:08:17.233264+00:00
-- url     : https://prove2.me/theorems/9fa69baa-ddd7-4e37-b901-8afff0a770a5
-- title:
--   Montgomery: dense zero of small
-- statement:
--   The Montgomery construction uses the dense zero of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L204-L226
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L204-L226

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.dense_zero_of_small {n : ℕ} (hD : Dense G part n (1 / (10 ^ 6 * (r : ℝ) ^ 3)))
    (hr : 1 ≤ r) (hsmall : n < 10 ^ 6 * r ^ 3) : Dense G part n 0 := by sorry
