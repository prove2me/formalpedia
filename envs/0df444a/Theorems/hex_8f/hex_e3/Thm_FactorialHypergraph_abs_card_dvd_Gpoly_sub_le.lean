-- Prove2me | Theorems.hex_8f.hex_e3.Thm_FactorialHypergraph_abs_card_dvd_Gpoly_sub_le
-- name    : FactorialHypergraph.abs_card_dvd_Gpoly_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:41.828285+00:00
-- url     : https://prove2.me/theorems/8fe35746-d758-5f01-9d78-adba8cfef43d
-- title:
--   Factorial Hypergraph: abs card dvd Gpoly sub le
-- statement:
--   **The local counting formula** `#{t ∈ T : d ∣ G(t)} = H ρ(d)/d + r_d` with
--   `|r_d| ≤ ρ(d)`, for every `d ≥ 1` coprime to `m`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L384-L449
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L384-L449

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.abs_card_dvd_Gpoly_sub_le {L m a d : ℕ} (hm : 0 < m) (hdvd : m ∣ fq a) (hd : 0 < d)
    (hcop : Nat.Coprime d m) :
    |(((Tset L m a).filter (fun t => d ∣ Gpoly m a t)).card : ℝ)
        - ((Tset L m a).card : ℝ) * (rootCount d : ℝ) / (d : ℝ)| ≤ (rootCount d : ℝ) := by sorry
