-- Prove2me | Theorems.hex_65.hex_09.Thm_PrimeGap186_kloosterman3_second_moment
-- name    : PrimeGap186.kloosterman3_second_moment
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:17:30.644209+00:00
-- url     : https://prove2.me/theorems/65095319-4398-5ff9-a004-8cd8c119fffd
-- title:
--   Exact full-field second moment of the normalized rank-three Kloosterman sum
-- statement:
--   For prime $p$, let $K_3(c)$ be the sum over triples with product $c$, divided by $p$ as in PrimeGaps186Defs. Then $p\sum_{c\in\mathbb F_p}|K_3(c)|^2=p(p-1)-1$. The sum includes $c=0$.
-- source:
--   Supporting lemma for PrimeGap186.kloosterman3_bound, https://prove2.me/theorems/b7f1738e-6344-59ab-8b9e-514c3ce4557a . Uses the PrimeGaps186Defs normalization from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs

namespace PrimeGap186

theorem kloosterman3_second_moment (p : ℕ) [Fact p.Prime] :
    (p : ℝ) * (∑ c : ZMod p, ‖normalizedKloosterman3 p c‖ ^ 2) =
      (p : ℝ) * (p - 1 : ℝ) - 1 := by sorry

end PrimeGap186
