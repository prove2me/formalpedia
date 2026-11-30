-- Prove2me | Theorems.hex_7c.hex_b5.Thm_FactorialHypergraph_card_roots_Gpoly
-- name    : FactorialHypergraph.card_roots_Gpoly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:38.296487+00:00
-- url     : https://prove2.me/theorems/7cb5877e-1774-5443-a6f9-d4174362b546
-- title:
--   Factorial Hypergraph: card roots Gpoly
-- statement:
--   The number of residues `r mod d` with `d ∣ G(r)` equals `ρ(d) = rootCount d`, for `d`
--   coprime to `m`: the affine substitution `t ↦ a + m t` is a bijection modulo `d`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L330-L380
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L330-L380

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.card_roots_Gpoly {m a d : ℕ} (_hm : 0 < m) (hdvd : m ∣ fq a) (hd : 0 < d)
    (hcop : Nat.Coprime d m) :
    ((Finset.range d).filter (fun r => d ∣ Gpoly m a r)).card = rootCount d := by sorry
