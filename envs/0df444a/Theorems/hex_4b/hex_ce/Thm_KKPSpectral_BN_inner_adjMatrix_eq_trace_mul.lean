-- Prove2me | Theorems.hex_4b.hex_ce.Thm_KKPSpectral_BN_inner_adjMatrix_eq_trace_mul
-- name    : KKPSpectral.BN.inner_adjMatrix_eq_trace_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:48:28.783958+00:00
-- url     : https://prove2.me/theorems/4bce817e-63bf-5bd7-8490-f8fed3448c43
-- title:
--   BN: inner adj Matrix eq trace mul
-- statement:
--   The adjacency matrix is symmetric, so the Frobenius pairing with itself is
--   the trace of the square.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean#L87-L90
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean#L87-L90

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

theorem KKPSpectral.BN.inner_adjMatrix_eq_trace_mul :
    inner (G.adjMatrix ℝ) (G.adjMatrix ℝ) =
      (G.adjMatrix ℝ * G.adjMatrix ℝ).trace := by sorry

alias «BN».«inner_adjMatrix_eq_trace_mul» := KKPSpectral.BN.inner_adjMatrix_eq_trace_mul
