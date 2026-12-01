-- Prove2me | Theorems.hex_a7.hex_16.Thm_KKP_forbidden_color_critical
-- name    : KKP.forbidden_color_critical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:49:27.453153+00:00
-- url     : https://prove2.me/theorems/a7162a35-c582-5ecc-a1c6-663739fe4b6a
-- title:
--   KKP: forbidden color critical
-- statement:
--   The forbidden graph is color-critical in the edge-deletion sense.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Bridge.lean#L272-L278
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Bridge.lean#L272-L278

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.forbidden_color_critical :
    ∃ i j : Fin 5, forbiddenGraph.Adj i j ∧
      (forbiddenGraph.deleteEdges {s(i, j)}).chromaticNumber < forbiddenGraph.chromaticNumber := by sorry
