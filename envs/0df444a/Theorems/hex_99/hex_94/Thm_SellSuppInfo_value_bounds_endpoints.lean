-- Prove2me | Theorems.hex_99.hex_94.Thm_SellSuppInfo_value_bounds_endpoints
-- name    : SellSuppInfo.value_bounds_endpoints
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:06:23.939848+00:00
-- url     : https://prove2.me/theorems/99949d77-cc32-525b-a905-cdc6da9fde1b
-- title:
--   Bounds and endpoints of the two-type value set
-- statement:
--   Every supplemental value satisfies $$0\le V(\sigma\mid\pi)\le\bar U-U(\pi).$$ For two private types the value set contains both $(0,0)$ and $(\bar V_L,\bar V_H)$. These endpoints delimit the values relevant to the broker’s scalar problem.
-- source:
--   Skënderaj, Selling Supplemental Information, https://arxiv.org/pdf/2511.14103v3, equations (4)–(8), pp. 9–10 and proof of Theorem 2(i), pp. 43–44.

import Definitions.hex_38.hex_55.Def_SellSuppInfo_TwoType
open SellSuppInfo

theorem SellSuppInfo.value_bounds_endpoints {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A) (πL πH : Signal Ω) : (∀ σ π : Signal Ω, V D σ π ∈ Set.Icc 0 (Vbar D π)) ∧ (0,0) ∈ valueSet D πL πH ∧ (Vbar D πL,Vbar D πH) ∈ valueSet D πL πH := by sorry
