-- Prove2me | Theorems.hex_aa.hex_87.Thm_KKP_witnessV_quadratic
-- name    : KKP.witnessV_quadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:59:03.372573+00:00
-- url     : https://prove2.me/theorems/aa872c64-e9dd-5b17-aed1-c9af73c7fe02
-- title:
--   KKP: witness V quadratic
-- statement:
--   Raw quadratic form of the second integer witness.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Witness.lean#L86-L94
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Witness.lean#L86-L94

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.witnessV_quadratic (s : ℕ) (hs : 0 < s) :
    witnessV s ⬝ᵥ (bridgeGraph s).adjMatrix ℝ *ᵥ witnessV s =
      (s : ℝ) * (114 * (s : ℝ) - 6) := by sorry
