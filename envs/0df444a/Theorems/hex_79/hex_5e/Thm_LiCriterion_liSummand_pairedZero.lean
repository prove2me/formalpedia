-- Prove2me | Theorems.hex_79.hex_5e.Thm_LiCriterion_liSummand_pairedZero
-- name    : LiCriterion.liSummand_pairedZero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:41.790873+00:00
-- url     : https://prove2.me/theorems/795ed373-c894-5218-afd7-3825045ab7d7
-- title:
--   Li Criterion: li Summand paired Zero
-- statement:
--   **The pairing inverts the exponent.**  `Aₙ(1-ρ) = 1 - (1 - 1/ρ)^{n+1}`, so that the paired
--   summand `Tₙ(ρ)` is `(1 - w^{-(n+1)}) + (1 - w^{n+1})` with `w = 1 - 1/ρ`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Fidelity.lean#L78-L85
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Fidelity.lean#L78-L85

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
set_option autoImplicit false
open LiCriterion
open Complex

theorem LiCriterion.liSummand_pairedZero (n : ℕ) (ρ : NontrivialZero) :
    liSummand n (pairedZero ρ) = 1 - (1 - 1 / ρ.val) ^ ((n : ℤ) + 1) := by sorry
