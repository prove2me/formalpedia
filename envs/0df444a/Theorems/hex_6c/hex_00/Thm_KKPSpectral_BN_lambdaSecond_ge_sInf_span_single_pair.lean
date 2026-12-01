-- Prove2me | Theorems.hex_6c.hex_00.Thm_KKPSpectral_BN_lambdaSecond_ge_sInf_span_single_pair
-- name    : KKPSpectral.BN.lambdaSecond_ge_sInf_span_single_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:20.401482+00:00
-- url     : https://prove2.me/theorems/6c00642f-58f8-5730-95fe-92414ea96ece
-- title:
--   BN: lambda Second ge s Inf span single pair
-- statement:
--   **SP14.** Courant-Fischer comparison on a coordinate 2-plane:
--   `lambdaSecond` is at least the infimum of the Rayleigh form on `span {e i, e j}`.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L263-L269
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L263-L269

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

theorem KKPSpectral.BN.lambdaSecond_ge_sInf_span_single_pair (hA : A.IsHermitian)
    [Nontrivial n] {i j : n} (hij : i ≠ j) :
    sInf (rayleighOnSpanPair A i j) ≤ lambdaSecond hA := by sorry

alias «BN».«lambdaSecond_ge_sInf_span_single_pair» := KKPSpectral.BN.lambdaSecond_ge_sInf_span_single_pair
