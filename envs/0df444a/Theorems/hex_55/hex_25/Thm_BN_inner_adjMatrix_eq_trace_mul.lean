-- Prove2me | Theorems.hex_55.hex_25.Thm_BN_inner_adjMatrix_eq_trace_mul
-- name    : BN.inner_adjMatrix_eq_trace_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:49.336127+00:00
-- url     : https://prove2.me/theorems/552592c7-4d53-4d19-a3fd-9006d2e35193
-- title:
--   BN: inner adj Matrix eq trace mul
-- statement:
--   The adjacency matrix is symmetric, so the Frobenius pairing with itself is
--   the trace of the square.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Spectrum.lean#L85-L88
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Spectrum.lean#L85-L88

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
set_option autoImplicit true
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

theorem BN.inner_adjMatrix_eq_trace_mul :
    inner (G.adjMatrix ℝ) (G.adjMatrix ℝ) =
      (G.adjMatrix ℝ * G.adjMatrix ℝ).trace := by sorry
