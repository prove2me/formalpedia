-- Prove2me | Theorems.hex_7f.hex_15.Thm_Prove2MeUpperLowerLurothInterval_Ioc_subset_setSum_eq_two
-- name    : Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum_eq_two
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:16:30.572274+00:00
-- url     : https://prove2.me/theorems/7f150428-5a7c-567f-87b6-d244bf86e215
-- title:
--   Reverse inclusion for k = 2
-- statement:
--   For $k = 2$, every real number in $(1, 2]$ lies in $\mathrm{upperDigitSet}(2) + \mathrm{lowerDigitSet}(2)$, since $1 \in \mathrm{upperDigitSet}(2)$ and $(0, 1] \subseteq \mathrm{lowerDigitSet}(2)$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (base case k = 2)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum_eq_two : Set.Ioc (diameter 2) (1 + diameter 2) ⊆ setSum (upperDigitSet 2) (lowerDigitSet 2) := by sorry
