-- Prove2me | Theorems.hex_b2.hex_ca.Thm_KKPSpectral_BN_lambdaSecond_nonneg_of_rayleighOnSpanPair_nonneg
-- name    : KKPSpectral.BN.lambdaSecond_nonneg_of_rayleighOnSpanPair_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:22.534338+00:00
-- url     : https://prove2.me/theorems/b2cacfed-f255-5722-979e-fc091927522d
-- title:
--   BN: lambda Second nonneg of rayleigh On Span Pair nonneg
-- statement:
--   If the Rayleigh form is nonnegative on the coordinate 2-plane, then
--   `0 ≤ lambdaSecond`.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L273-L278
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L273-L278

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem KKPSpectral.BN.lambdaSecond_nonneg_of_rayleighOnSpanPair_nonneg (hA : A.IsHermitian)
    [Nontrivial n] {i j : n} (hij : i ≠ j)
    (hnn : ∀ t ∈ rayleighOnSpanPair A i j, 0 ≤ t) :
    0 ≤ lambdaSecond hA := by sorry

alias «BN».«lambdaSecond_nonneg_of_rayleighOnSpanPair_nonneg» := KKPSpectral.BN.lambdaSecond_nonneg_of_rayleighOnSpanPair_nonneg
