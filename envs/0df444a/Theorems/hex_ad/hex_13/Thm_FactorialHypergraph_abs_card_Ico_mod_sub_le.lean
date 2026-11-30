-- Prove2me | Theorems.hex_ad.hex_13.Thm_FactorialHypergraph_abs_card_Ico_mod_sub_le
-- name    : FactorialHypergraph.abs_card_Ico_mod_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:56.158138+00:00
-- url     : https://prove2.me/theorems/ad13d8fa-67f8-5055-aff1-dad6ed2a5d47
-- title:
--   Factorial Hypergraph: abs card Ico mod sub le
-- statement:
--   Counting the elements of an interval in a fixed residue class: the count differs from
--   `(length)/d` by at most `1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L286-L324
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L286-L324

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.abs_card_Ico_mod_sub_le (t₀ t₁ d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |((((Finset.Ico t₀ t₁).filter (fun t => t % d = r)).card : ℝ)) -
      ((Finset.Ico t₀ t₁).card : ℝ) / (d : ℝ)| ≤ 1 := by sorry
