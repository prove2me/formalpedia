-- Prove2me | Theorems.hex_8b.hex_05.Thm_Nikodym_LowerBound_idealOfVars_isPrime
-- name    : Nikodym.LowerBound.idealOfVars_isPrime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:57:53.006319+00:00
-- url     : https://prove2.me/theorems/8b0534c1-bbb7-5caf-9212-6c1521a3b06b
-- title:
--   Lower Bound: ideal Of Vars is Prime
-- statement:
--   Blueprint A02.b: `𝔪ₙ` is a prime ideal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L143-L144
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L143-L144

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}

theorem Nikodym.LowerBound.idealOfVars_isPrime : (idealOfVars (Fin n) K).IsPrime := by sorry
