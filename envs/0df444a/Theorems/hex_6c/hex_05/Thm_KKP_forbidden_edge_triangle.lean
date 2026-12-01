-- Prove2me | Theorems.hex_6c.hex_05.Thm_KKP_forbidden_edge_triangle
-- name    : KKP.forbidden_edge_triangle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:48:39.393157+00:00
-- url     : https://prove2.me/theorems/6c05b433-f415-5b00-9a7c-e76f0edb7654
-- title:
--   KKP: forbidden edge triangle
-- statement:
--   Every edge of the forbidden graph is in a triangle.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Bridge.lean#L64-L67
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Bridge.lean#L64-L67

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
set_option autoImplicit true
@[expose] public section
public section
open KKP

theorem KKP.forbidden_edge_triangle {i j : Fin 5} (h : forbiddenGraph.Adj i j) :
    ∃ k : Fin 5, forbiddenGraph.Adj i k ∧ forbiddenGraph.Adj j k := by sorry
