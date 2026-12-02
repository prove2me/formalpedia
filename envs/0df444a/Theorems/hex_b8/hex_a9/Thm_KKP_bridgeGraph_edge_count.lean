-- Prove2me | Theorems.hex_b8.hex_a9.Thm_KKP_bridgeGraph_edge_count
-- name    : KKP.bridgeGraph_edge_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:57:56.064709+00:00
-- url     : https://prove2.me/theorems/b8a967a9-14af-59b8-b9f5-c0004c415075
-- title:
--   KKP: bridge Graph edge count
-- statement:
--   The graph has exactly `3s²+7` unordered edges.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Witness.lean#L107-L122
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Witness.lean#L107-L122

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.bridgeGraph_edge_count (s : ℕ) (hs : 0 < s) :
    (bridgeGraph s).edgeFinset.card = 3 * s ^ 2 + 7 := by sorry
