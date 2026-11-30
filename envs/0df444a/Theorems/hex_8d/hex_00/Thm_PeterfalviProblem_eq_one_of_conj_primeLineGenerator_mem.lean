-- Prove2me | Theorems.hex_8d.hex_00.Thm_PeterfalviProblem_eq_one_of_conj_primeLineGenerator_mem
-- name    : PeterfalviProblem.eq_one_of_conj_primeLineGenerator_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:33:37.337341+00:00
-- url     : https://prove2.me/theorems/8d003f82-c3c7-5fe3-9000-56e63060334d
-- title:
--   Peterfalvi Problem: eq one of conj prime Line Generator mem
-- statement:
--   The element `x = inl 1` normalizes no nontrivial element of `U`: if `x · u · x⁻¹` lies in `U`,
--   then `u = 1`. Indeed `x · u · x⁻¹ = inl (1 - u) · u`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/FrobeniusGroup.lean#L86-L97
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Basic/FrobeniusGroup.lean#L86-L97

import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ) [Fact p.Prime]

theorem PeterfalviProblem.eq_one_of_conj_primeLineGenerator_mem (u : normOneUnits p q)
    (h : primeLineGenerator p q * SemidirectProduct.inr u * (primeLineGenerator p q)⁻¹ ∈
      normOneFrobeniusComplement p q) : u = 1 := by sorry
