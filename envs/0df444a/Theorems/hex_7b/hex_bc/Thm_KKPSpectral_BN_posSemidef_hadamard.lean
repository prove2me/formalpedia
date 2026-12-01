-- Prove2me | Theorems.hex_7b.hex_bc.Thm_KKPSpectral_BN_posSemidef_hadamard
-- name    : KKPSpectral.BN.posSemidef_hadamard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:24.405159+00:00
-- url     : https://prove2.me/theorems/7bbcf06c-f634-5343-aab6-b9edcff16fb9
-- title:
--   BN: pos Semidef hadamard
-- statement:
--   **Schur product theorem** (real PSD version): the Hadamard product of
--   positive semidefinite matrices is positive semidefinite.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L214-L220
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L214-L220

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}

theorem KKPSpectral.BN.posSemidef_hadamard [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (X ⊙ Y).PosSemidef := by sorry

alias «BN».«posSemidef_hadamard» := KKPSpectral.BN.posSemidef_hadamard
