-- Prove2me | Theorems.hex_7e.hex_cb.Thm_MazurProof_N13GaussianGlobalArithmetic_g_mul_conj
-- name    : MazurProof.N13GaussianGlobalArithmetic.g_mul_conj
-- status  : Proved
-- author  : @xuanji
-- created : 2026-10-09T04:39:26.113357+00:00
-- url     : https://prove2.me/theorems/7ecbb734-eca2-4124-9223-155d889e42f7
-- title:
--   Mazur 13 port: g_mul_conj
-- statement:
--   The displayed cubic and its conjugate recover the exact N13 sextic.
--
--   This lemma is one step of a machine-checked proof that the genus-two curve $$Y^2 = X^6+4X^5+6X^4+2X^3+X^2+2X+1$$ (a model of $X_1(13)$) has no rational affine points other than the cusps $X\in\{0,-1\}$, which gives the case $N=13$ of Mazur's torsion theorem. The proof is Xiang Huang's Lean development, ported to this Mathlib and split into one node per large lemma; definitions live in the layered entries `MazurN13_L0`, `MazurN13_L1`, ….
-- source:
--   Xiang Huang, FLT fork, https://github.com/xiangyazi24/FLT/blob/51bbb4f/FLT/Assumptions/MazurProof/N13GaussianGlobalArithmetic.lean#L61

import Mathlib
import Definitions.hex_6d.hex_c4.Def_MazurN13_L2

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MazurProof MazurProof.N13GaussianGlobalArithmetic
open Polynomial

theorem MazurProof.N13GaussianGlobalArithmetic.g_mul_conj : g * gConj = n13F := by sorry
