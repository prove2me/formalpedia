-- Prove2me | Theorems.hex_60.hex_bb.Thm_MazurProof_N13GlobalKummerSimpleRootParity_normalizedKummerInteger_ne_zero
-- name    : MazurProof.N13GlobalKummerSimpleRootParity.normalizedKummerInteger_ne_zero
-- status  : Proved
-- author  : @xuanji
-- created : 2026-10-09T07:55:48.92615+00:00
-- url     : https://prove2.me/theorems/60bbfc5b-01a6-4095-8d03-098cc38e20fe
-- title:
--   Mazur 13 port: normalizedKummerInteger_ne_zero
-- statement:
--   The normalized Kummer integer is nonzero.
--
--   This lemma is one step of a machine-checked proof that the genus-two curve $$Y^2 = X^6+4X^5+6X^4+2X^3+X^2+2X+1$$ (a model of $X_1(13)$) has no rational affine points other than the cusps $X\in\{0,-1\}$, which gives the case $N=13$ of Mazur's torsion theorem. The proof is Xiang Huang's Lean development, ported to this Mathlib and split into one node per large lemma; definitions live in the layered entries `MazurN13_L0`, `MazurN13_L1`, ….
-- source:
--   Xiang Huang, FLT fork, https://github.com/xiangyazi24/FLT/blob/51bbb4f/FLT/Assumptions/MazurProof/N13GlobalKummerSimpleRootParity.lean#L292

import Mathlib
import Definitions.hex_17.hex_d4.Def_MazurN13_L4

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MazurProof MazurProof.N13GlobalKummerSimpleRootParity
open Polynomial
open IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors
open N13GlobalKummerNormalization
open N13GlobalKummerIdealSquare
open N13GoodPrimeSimpleRoot
attribute [local instance] MazurProof.N13GlobalKummerSimpleRootParity.fieldL
attribute [local instance] MazurProof.N13GlobalKummerSimpleRootParity.dedekindO
attribute [local instance] MazurProof.N13GlobalKummerSimpleRootParity.fractionRingOL
attribute [local instance] MazurProof.N13GlobalKummerSimpleRootParity.charZeroL
attribute [local instance] MazurProof.N13GlobalKummerSimpleRootParity.charZeroCompletion

theorem MazurProof.N13GlobalKummerSimpleRootParity.normalizedKummerInteger_ne_zero (D : N13LowDegreeKummerHom.LowRep) : normalizedKummerInteger D ≠ 0 := by sorry
