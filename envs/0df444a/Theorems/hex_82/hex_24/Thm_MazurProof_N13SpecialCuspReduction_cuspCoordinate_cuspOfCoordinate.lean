-- Prove2me | Theorems.hex_82.hex_24.Thm_MazurProof_N13SpecialCuspReduction_cuspCoordinate_cuspOfCoordinate
-- name    : MazurProof.N13SpecialCuspReduction.cuspCoordinate_cuspOfCoordinate
-- status  : Proved
-- author  : @xuanji
-- created : 2026-10-09T05:28:38.604444+00:00
-- url     : https://prove2.me/theorems/8224986b-d561-4313-925c-0462ffadaece
-- title:
--   Mazur 13 port: cuspCoordinate_cuspOfCoordinate
-- statement:
--   Supporting lemma `cuspCoordinate_cuspOfCoordinate` (namespace `MazurProof.N13SpecialCuspReduction`).
--
--   This lemma is one step of a machine-checked proof that the genus-two curve $$Y^2 = X^6+4X^5+6X^4+2X^3+X^2+2X+1$$ (a model of $X_1(13)$) has no rational affine points other than the cusps $X\in\{0,-1\}$, which gives the case $N=13$ of Mazur's torsion theorem. The proof is Xiang Huang's Lean development, ported to this Mathlib and split into one node per large lemma; definitions live in the layered entries `MazurN13_L0`, `MazurN13_L1`, ….
-- source:
--   Xiang Huang, FLT fork, https://github.com/xiangyazi24/FLT/blob/51bbb4f/FLT/Assumptions/MazurProof/N13SpecialCuspReduction.lean#L59

import Mathlib
import Definitions.hex_6d.hex_c4.Def_MazurN13_L2

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MazurProof MazurProof.N13SpecialCuspReduction
open N13AbelFiberTwoModel

theorem MazurProof.N13SpecialCuspReduction.cuspCoordinate_cuspOfCoordinate (z : BasePoint × K) : cuspCoordinate (cuspOfCoordinate z) = z := by sorry
