-- Prove2me | Theorems.hex_cd.hex_32.Thm_BN_trace_adjMatrix_mul_self
-- name    : BN.trace_adjMatrix_mul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:45.134582+00:00
-- url     : https://prove2.me/theorems/cd323889-62f1-52e4-880d-4248e9d010a1
-- title:
--   BN: trace adj Matrix mul self
-- statement:
--   The diagonal of `A_G²` records vertex degrees.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Spectrum.lean#L91-L93
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Spectrum.lean#L91-L93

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

theorem BN.trace_adjMatrix_mul_self :
    (G.adjMatrix ℝ * G.adjMatrix ℝ).trace = ∑ v, (G.degree v : ℝ) := by sorry
