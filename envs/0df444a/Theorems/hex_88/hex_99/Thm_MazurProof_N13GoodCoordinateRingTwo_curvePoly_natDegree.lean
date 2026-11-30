-- Prove2me | Theorems.hex_88.hex_99.Thm_MazurProof_N13GoodCoordinateRingTwo_curvePoly_natDegree
-- name    : MazurProof.N13GoodCoordinateRingTwo.curvePoly_natDegree
-- status  : Proved
-- author  : @xuanji
-- created : 2026-10-09T03:27:54.367629+00:00
-- url     : https://prove2.me/theorems/8899c043-407b-4cc5-b2ba-e1895435372c
-- title:
--   Mazur 13 port: curvePoly_natDegree
-- statement:
--   Supporting lemma `curvePoly_natDegree` (namespace `MazurProof.N13GoodCoordinateRingTwo`).
--
--   This lemma is one step of a machine-checked proof that the genus-two curve $$Y^2 = X^6+4X^5+6X^4+2X^3+X^2+2X+1$$ (a model of $X_1(13)$) has no rational affine points other than the cusps $X\in\{0,-1\}$, which gives the case $N=13$ of Mazur's torsion theorem. The proof is Xiang Huang's Lean development, ported to this Mathlib and split into one node per large lemma; definitions live in the layered entries `MazurN13_L0`, `MazurN13_L1`, ….
-- source:
--   Xiang Huang, FLT fork, https://github.com/xiangyazi24/FLT/blob/51bbb4f/FLT/Assumptions/MazurProof/N13GoodCoordinateRingTwo.lean#L64

import Mathlib
import Definitions.hex_7c.hex_49.Def_MazurN13_L0

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MazurProof MazurProof.N13GoodCoordinateRingTwo
open Polynomial
open FractionalIdeal (coeIdeal_mul)
open scoped nonZeroDivisors

theorem MazurProof.N13GoodCoordinateRingTwo.curvePoly_natDegree : curvePoly.natDegree = 2 := by sorry
