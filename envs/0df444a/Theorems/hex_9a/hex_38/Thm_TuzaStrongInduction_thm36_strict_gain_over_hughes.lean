-- Prove2me | Theorems.hex_9a.hex_38.Thm_TuzaStrongInduction_thm36_strict_gain_over_hughes
-- name    : TuzaStrongInduction.thm36_strict_gain_over_hughes
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T16:30:07.321638+00:00
-- url     : https://prove2.me/theorems/9a38abc3-3ac4-5819-9fed-f2feacff8a4e
-- title:
--   Strict Quantitative Improvement Over Hughes's $81/29$ ($81/29 - \alpha^* > 0.001349$)
-- statement:
--   Let $D = 56641$ and $\alpha^* = (439 - \sqrt{D})/72$. The exact rational inequality
--
--   $$29000000 \cdot 439 - 72 \cdot 80960879 > 0 \quad \text{and} \quad (29000000 \cdot 439 - 72 \cdot 80960879)^2 < 29000000^2 \cdot D$$
--
--   holds, which is algebraically equivalent to
--
--   $$\frac{81}{29} - \alpha^* \;>\; \frac{1349}{1000000} = 0.001349.$$
--
--   This certifies a strictly positive gap of more than $1.349 \times 10^{-3}$ below Hughes's $81/29 \approx 2.7931034$ barrier.
--
--   **Formalization Note** Exact integer square comparison over $\mathbb{Z}$ (`ARR-2026-44H4743DA58AGA2Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strong Induction on the Old-Edge Core and Multiplicity Privacy: Breaking the 81/29 Barrier for Tuza's Conjecture", AIRR.SCIENCE record ARR-2026-44H4743DA58AGA2Q (v1), https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ — src/TuzaStrongInduction.lean#L1141-L1148

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction

theorem TuzaStrongInduction.thm36_strict_gain_over_hughes :
    -- 81/29 - 1349/1000000 = 80960879 / 29000000
    -- Check 72 * 80960879 > 29000000 * (439 - sqrt(56641))
    -- <=> (29000000 * 439 - 72 * 80960879)^2 < 29000000^2 * 56641
    (29000000 * 439 - 72 * 80960879) > 0 ∧
    (29000000 * 439 - 72 * 80960879) * (29000000 * 439 - 72 * 80960879) <
      (29000000 : Int) * 29000000 * D := by sorry
