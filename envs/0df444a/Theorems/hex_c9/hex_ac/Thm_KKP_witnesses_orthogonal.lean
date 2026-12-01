-- Prove2me | Theorems.hex_c9.hex_ac.Thm_KKP_witnesses_orthogonal
-- name    : KKP.witnesses_orthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:49:14.593457+00:00
-- url     : https://prove2.me/theorems/c9ac4f8c-5db8-5268-95ee-a464699594ef
-- title:
--   KKP: witnesses orthogonal
-- statement:
--   The integer witnesses are perpendicular.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Bridge.lean#L219-L222
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Bridge.lean#L219-L222

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.witnesses_orthogonal (s : ℕ) (hs : 0 < s) :
    witnessU s ⬝ᵥ witnessV s = 0 := by sorry
