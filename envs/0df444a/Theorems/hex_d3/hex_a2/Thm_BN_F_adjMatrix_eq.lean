-- Prove2me | Theorems.hex_d3.hex_a2.Thm_BN_F_adjMatrix_eq
-- name    : BN.F_adjMatrix_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:51:18.365056+00:00
-- url     : https://prove2.me/theorems/d3a2fc4c-9d53-5aa0-836c-28779ee35bc5
-- title:
--   BN: F adj Matrix eq
-- statement:
--   **SP16.** On a noncomplete graph the positive-part squares in `F` are
--   `lambda1 ^ 2` and `lambda2 ^ 2`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L343-L350
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L343-L350

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem BN.F_adjMatrix_eq [Nontrivial V] (hG : G ≠ ⊤) :
    F (G.isHermitian_adjMatrix ℝ) = lambda1 G ^ 2 + lambda2 G ^ 2 := by sorry
