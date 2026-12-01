-- Prove2me | Theorems.hex_64.hex_e0.Thm_KKPSpectral_BN_posSemidef_hadamard_self
-- name    : KKPSpectral.BN.posSemidef_hadamard_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:47:57.904592+00:00
-- url     : https://prove2.me/theorems/64e0f006-0526-523b-afc2-325234dc4637
-- title:
--   BN: pos Semidef hadamard self
-- statement:
--   The entrywise square of a real PSD matrix is PSD.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L223-L225
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Inner.lean#L223-L225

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

theorem KKPSpectral.BN.posSemidef_hadamard_self [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) : (X ⊙ X).PosSemidef := by sorry

alias «BN».«posSemidef_hadamard_self» := KKPSpectral.BN.posSemidef_hadamard_self
