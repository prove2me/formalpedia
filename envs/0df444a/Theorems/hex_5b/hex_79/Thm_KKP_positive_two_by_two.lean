-- Prove2me | Theorems.hex_5b.hex_79.Thm_KKP_positive_two_by_two
-- name    : KKP.positive_two_by_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:59:13.452865+00:00
-- url     : https://prove2.me/theorems/5b79ab35-ec1d-53ec-98e4-9876bba38945
-- title:
--   KKP: positive two by two
-- statement:
--   A real symmetric two-by-two matrix with a positive first diagonal and nonnegative determinant
--   is positive semidefinite.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L50-L59
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L50-L59

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.positive_two_by_two (a b c : ℝ) (ha : 0 < a) (hd : 0 ≤ a * b - c ^ 2) :
    (!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by sorry
