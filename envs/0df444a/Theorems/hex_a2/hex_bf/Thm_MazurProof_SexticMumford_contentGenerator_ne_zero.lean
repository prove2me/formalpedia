-- Prove2me | Theorems.hex_a2.hex_bf.Thm_MazurProof_SexticMumford_contentGenerator_ne_zero
-- name    : MazurProof.SexticMumford.contentGenerator_ne_zero
-- status  : Proved
-- author  : @xuanji
-- created : 2026-10-09T03:51:48.840986+00:00
-- url     : https://prove2.me/theorems/a2bf1cec-4267-48ba-bb6a-5c990426e50d
-- title:
--   Mazur 13 port: contentGenerator_ne_zero
-- statement:
--   Supporting lemma `contentGenerator_ne_zero` (namespace `MazurProof.SexticMumford`).
--
--   This lemma is one step of a machine-checked proof that the genus-two curve $$Y^2 = X^6+4X^5+6X^4+2X^3+X^2+2X+1$$ (a model of $X_1(13)$) has no rational affine points other than the cusps $X\in\{0,-1\}$, which gives the case $N=13$ of Mazur's torsion theorem. The proof is Xiang Huang's Lean development, ported to this Mathlib and split into one node per large lemma; definitions live in the layered entries `MazurN13_L0`, `MazurN13_L1`, ….
-- source:
--   Xiang Huang, FLT fork, https://github.com/xiangyazi24/FLT/blob/51bbb4f/FLT/Assumptions/MazurProof/SexticMumfordPrimitivePart.lean#L122

import Mathlib
import Definitions.hex_c8.hex_44.Def_MazurN13_L1

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MazurProof MazurProof.SexticMumford
open Polynomial
open scoped nonZeroDivisors
universe u
variable {K : Type u} [Field K]
variable (M : Model K)

theorem MazurProof.SexticMumford.contentGenerator_ne_zero (J : Ideal (CoordinateRing M)) (hJ : J ≠ ⊥) : contentGenerator M J ≠ 0 := by sorry
