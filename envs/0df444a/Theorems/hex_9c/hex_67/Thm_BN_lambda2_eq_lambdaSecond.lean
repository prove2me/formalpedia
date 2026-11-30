-- Prove2me | Theorems.hex_9c.hex_67.Thm_BN_lambda2_eq_lambdaSecond
-- name    : BN.lambda2_eq_lambdaSecond
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:32.423408+00:00
-- url     : https://prove2.me/theorems/9c671831-0f90-54a7-a04e-d2bc99a43a04
-- title:
--   BN: lambda2 eq lambda Second
-- statement:
--   The BN construction uses the lambda2 eq lambda Second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L297-L299
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L297-L299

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

theorem BN.lambda2_eq_lambdaSecond [Nontrivial V] :
    lambda2 G = lambdaSecond (G.isHermitian_adjMatrix ℝ) := by sorry
