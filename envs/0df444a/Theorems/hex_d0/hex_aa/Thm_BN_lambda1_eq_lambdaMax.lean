-- Prove2me | Theorems.hex_d0.hex_aa.Thm_BN_lambda1_eq_lambdaMax
-- name    : BN.lambda1_eq_lambdaMax
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:48:05.216552+00:00
-- url     : https://prove2.me/theorems/d0aa3bb3-662d-5469-98f3-fb2611193b55
-- title:
--   BN: lambda1 eq lambda Max
-- statement:
--   The BN construction uses the lambda1 eq lambda Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L301-L303
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L301-L303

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

theorem BN.lambda1_eq_lambdaMax [Nonempty V] :
    lambda1 G = lambdaMax (G.isHermitian_adjMatrix ℝ) := by sorry
