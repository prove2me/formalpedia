-- Prove2me | Theorems.hex_bd.hex_01.Thm_PalomarSnapshot_vandermonde
-- name    : PalomarSnapshot.vandermonde
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:33:30.212848+00:00
-- url     : https://prove2.me/theorems/bd0148f1-acba-594c-b900-ecc1042f885e
-- title:
--   Palomar Snapshot: vandermonde
-- statement:
--   Chu–Vandermonde for rising factorials over any commutative semiring.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L66-L70
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L66-L70

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]

theorem PalomarSnapshot.vandermonde {A : Type*} [CommSemiring A] (r s : A) (n : ℕ) :
    (ascPochhammer A n).eval (r + s) =
      ∑ ij ∈ Finset.antidiagonal n, (n.choose ij.1 : A) *
        ((ascPochhammer A ij.1).eval r * (ascPochhammer A ij.2).eval s) := by sorry
