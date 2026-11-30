-- Prove2me | Theorems.hex_88.hex_e7.Thm_BN_lambdaSecond_le_lambdaMax
-- name    : BN.lambdaSecond_le_lambdaMax
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:38.972856+00:00
-- url     : https://prove2.me/theorems/88e71975-c9b1-42b0-88df-da5003affc63
-- title:
--   BN: lambda Second le lambda Max
-- statement:
--   The BN construction uses the lambda Second le lambda Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L337-L339
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L337-L339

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

theorem BN.lambdaSecond_le_lambdaMax (hA : A.IsHermitian) [Nontrivial n] :
    lambdaSecond hA ≤ lambdaMax hA := by sorry
