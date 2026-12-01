-- Prove2me | Theorems.hex_62.hex_9d.Thm_KKP_witnessU_norm
-- name    : KKP.witnessU_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:49:19.03562+00:00
-- url     : https://prove2.me/theorems/629d8d90-ff0b-55ae-aab0-7b2d50ad4511
-- title:
--   KKP: witness U norm
-- statement:
--   Squared norm of the first witness.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Bridge.lean#L225-L226
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Bridge.lean#L225-L226

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.witnessU_norm (s : ℕ) : witnessU s ⬝ᵥ witnessU s = 3 * (s : ℝ) := by sorry
