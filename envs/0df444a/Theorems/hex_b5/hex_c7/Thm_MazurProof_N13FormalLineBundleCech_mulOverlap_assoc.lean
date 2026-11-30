-- Prove2me | Theorems.hex_b5.hex_c7.Thm_MazurProof_N13FormalLineBundleCech_mulOverlap_assoc
-- name    : MazurProof.N13FormalLineBundleCech.mulOverlap_assoc
-- status  : Proved
-- author  : @xuanji
-- created : 2026-10-09T07:29:27.352028+00:00
-- url     : https://prove2.me/theorems/b5c77534-6382-4cd1-87a9-f030dc292c3a
-- title:
--   Mazur 13 port: mulOverlap_assoc
-- statement:
--   Supporting lemma `mulOverlap_assoc` (namespace `MazurProof.N13FormalLineBundleCech`).
--
--   This lemma is one step of a machine-checked proof that the genus-two curve $$Y^2 = X^6+4X^5+6X^4+2X^3+X^2+2X+1$$ (a model of $X_1(13)$) has no rational affine points other than the cusps $X\in\{0,-1\}$, which gives the case $N=13$ of Mazur's torsion theorem. The proof is Xiang Huang's Lean development, ported to this Mathlib and split into one node per large lemma; definitions live in the layered entries `MazurN13_L0`, `MazurN13_L1`, ….
-- source:
--   Xiang Huang, FLT fork, https://github.com/xiangyazi24/FLT/blob/51bbb4f/FLT/Assumptions/MazurProof/N13FormalLineBundleCech.lean#L102

import Mathlib
import Definitions.hex_17.hex_d4.Def_MazurN13_L4

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MazurProof MazurProof.N13FormalLineBundleCech
open HahnSeries
open scoped LaurentSeries
attribute [local instance] MazurProof.N13FormalLineBundleCech.instFactPrimeOfNatNat_fLT

theorem MazurProof.N13FormalLineBundleCech.mulOverlap_assoc {R : Type*} [CommRing R] (x y z : N13CechLaurentSeriesCore.Overlap (R := R)) : mulOverlap (mulOverlap x y) z = mulOverlap x (mulOverlap y z) := by sorry
