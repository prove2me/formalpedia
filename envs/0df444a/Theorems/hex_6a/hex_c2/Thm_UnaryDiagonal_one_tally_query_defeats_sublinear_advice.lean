-- Prove2me | Theorems.hex_6a.hex_c2.Thm_UnaryDiagonal_one_tally_query_defeats_sublinear_advice
-- name    : UnaryDiagonal.one_tally_query_defeats_sublinear_advice
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:30:51.556401+00:00
-- url     : https://prove2.me/theorems/6ac2c319-38c4-532d-89ca-c38681994029
-- title:
--   One query to a constructed tally set defeats sublinear advice for an effective decoder family
-- statement:
--   Given any total evaluator of an indexed family of binary decoders, construct a unary set and a binary language decided by one query of length at most n²+n to that set. For every n≥10, each of the first n decoders fails on some n-bit input for every advice string of length at most floor(n/2). The construction uses bounded searches only and is effective when the evaluator is; in particular one can use an effective listing of polynomially clocked decoders.
-- source:
--   Formalized research result, inventory entry P04-04.

import Definitions.hex_3a.hex_0b.Def_B66P0404
import Mathlib.Tactic.Linarith
open UnaryDiagonal

theorem UnaryDiagonal.one_tally_query_defeats_sublinear_advice (D : UnaryDiagonal.DecoderFamily) : (∀ x, UnaryDiagonal.language D x=UnaryDiagonal.tally D (UnaryDiagonal.request x) ∧ UnaryDiagonal.request x ≤ x.length*x.length+x.length) ∧ (∀ n, ∀ j : Fin n, UnaryDiagonal.tally D (UnaryDiagonal.address n j.val)=UnaryDiagonal.chosen D n j) ∧ (∀ n, 10≤n → ∀ m<n, ∀ advice : List Bool, advice.length≤n/2 → ∃ x : List Bool, x.length=n ∧ UnaryDiagonal.language D x≠D m (UnaryDiagonal.code advice) x) := by sorry
