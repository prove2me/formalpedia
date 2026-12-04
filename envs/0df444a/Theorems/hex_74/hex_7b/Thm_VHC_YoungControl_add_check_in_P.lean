-- Prove2me | Theorems.hex_74.hex_7b.Thm_VHC_YoungControl_add_check_in_P
-- name    : VHC.YoungControl.add_check_in_P
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:01:26.374337+00:00
-- url     : https://prove2.me/theorems/747bfff5-954a-5c46-88e9-bbabafa451c5
-- title:
--   Young voter addition checking language is in P
-- statement:
--   A deterministic Cook one-tape Turing machine decides the two-separator checking language in polynomial time. The checker validates the input, action, and preferred-candidate witness, and verifies the score comparison for a decoded rival subelectorate.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems (AAAI 2019), https://arxiv.org/abs/1811.05438, Theorems 9 and 10. Supporting formalization of the Young upper bounds.

import Definitions.hex_fe.hex_0d.Def_VHC_YoungControlCheck
open VHC VHC.YoungControl

theorem VHC.YoungControl.add_check_in_P : BudgetCoreExchange.checkLang₂ (check add) ∈ CookPvsNP.P (Option (Sym ⊕ Sym)) := by sorry
