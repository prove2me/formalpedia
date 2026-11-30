-- Prove2me | Theorems.hex_c7.hex_bb.Thm_FactorialHypergraph_RainbowCover_not_dvd_res
-- name    : FactorialHypergraph.RainbowCover.not_dvd_res
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:32:17.818791+00:00
-- url     : https://prove2.me/theorems/c7bbda4c-5424-523a-b241-d8a254e5709c
-- title:
--   Rainbow Cover: not dvd res
-- statement:
--   The selected residues are nonzero modulo their colour.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CRTCover.lean#L36-L46
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/CRTCover.lean#L36-L46

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
open FactorialHypergraph.RainbowCover

theorem FactorialHypergraph.RainbowCover.not_dvd_res (C : RainbowCover L) {q : ℕ} (hq : q ∈ C.Q) : ¬ (q ∣ C.res q) := by sorry
