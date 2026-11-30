-- Prove2me | Theorems.hex_bf.hex_5e.Thm_GleasonFinite_reTr_eq
-- name    : GleasonFinite.reTr_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:34:36.242999+00:00
-- url     : https://prove2.me/theorems/bf5e4c6f-f244-5f42-845e-d6359ccbfef9
-- title:
--   Gleason Finite: re Tr eq
-- statement:
--   `reTr` is the real part of the trace of the matrix.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Bridge.lean#L65-L66
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Bridge.lean#L65-L66

module
public import Definitions.hex_59.hex_be.Def_GleasonFinite_Defs
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_40.hex_83.Def_GleasonFinite_Bridge
set_option autoImplicit false
@[expose] public section
public section
open LeanEval.Analysis Module
open scoped ComplexOrder
open GleasonFinite
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

theorem GleasonFinite.reTr_eq (A : H →L[ℂ] H) : reTr A = ((toMat A).trace).re := by sorry
