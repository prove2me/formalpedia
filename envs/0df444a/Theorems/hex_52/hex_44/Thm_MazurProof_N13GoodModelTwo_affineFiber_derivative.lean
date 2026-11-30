-- Prove2me | Theorems.hex_52.hex_44.Thm_MazurProof_N13GoodModelTwo_affineFiber_derivative
-- name    : MazurProof.N13GoodModelTwo.affineFiber_derivative
-- status  : Proved
-- author  : @xuanji
-- created : 2026-10-09T03:28:02.068651+00:00
-- url     : https://prove2.me/theorems/52446af5-7808-4f64-be2e-0eedce6a6d7a
-- title:
--   Mazur 13 port: affineFiber_derivative
-- statement:
--   Supporting lemma `affineFiber_derivative` (namespace `MazurProof.N13GoodModelTwo`).
--
--   This lemma is one step of a machine-checked proof that the genus-two curve $$Y^2 = X^6+4X^5+6X^4+2X^3+X^2+2X+1$$ (a model of $X_1(13)$) has no rational affine points other than the cusps $X\in\{0,-1\}$, which gives the case $N=13$ of Mazur's torsion theorem. The proof is Xiang Huang's Lean development, ported to this Mathlib and split into one node per large lemma; definitions live in the layered entries `MazurN13_L0`, `MazurN13_L1`, ….
-- source:
--   Xiang Huang, FLT fork, https://github.com/xiangyazi24/FLT/blob/51bbb4f/FLT/Assumptions/MazurProof/N13GoodModelTwo.lean#L167

import Mathlib
import Definitions.hex_7c.hex_49.Def_MazurN13_L0

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MazurProof MazurProof.N13GoodModelTwo
open scoped CharTwo
open Polynomial
universe u
variable {R : Type u} [CommRing R]

theorem MazurProof.N13GoodModelTwo.affineFiber_derivative (x : R) : (affineFiber x).derivative = 2 * X + C (h x) := by sorry
