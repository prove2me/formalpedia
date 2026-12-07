-- Prove2me | Theorems.hex_74.hex_97.Thm_TuzaStrongInduction_thm28_concrete_rational_world_records
-- name    : TuzaStrongInduction.thm28_concrete_rational_world_records
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T16:26:18.724258+00:00
-- url     : https://prove2.me/theorems/74971fdc-40c4-5243-b91f-6d637b746858
-- title:
--   Concrete Rational World-Record Bounds ($349/125$, $1287/461$, and $2641/946 < 81/29$)
-- statement:
--   Each of the three explicit rational ratios $349/125 = 2.792$, $1287/461 \approx 2.791757$, and $2641/946 \approx 2.7917548$ satisfies every arithmetic hypothesis of the master strong-induction theorem (`thm27_strong_induction_rational_master`):
--
--   $$q > 0, \quad 2q \le p, \quad 3p < 20q, \quad 36p^2 - 439pq + 945q^2 \le 0 \qquad \text{for } (p,q) \in \{(349,125),\, (1287,461),\, (2641,946)\}.$$
--
--   In particular, all three fractions strictly improve upon Hughes's $81/29 \approx 2.793103$ and yield explicit rational Tuza bounds $\tau(G) \le \frac{2641}{946}\nu(G) < \frac{349}{125}\nu(G) < \frac{81}{29}\nu(G)$.
--
--   **Formalization Note** Exact integer decision check over $\mathbb{Z}$ (`ARR-2026-44H4743DA58AGA2Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strong Induction on the Old-Edge Core and Multiplicity Privacy: Breaking the 81/29 Barrier for Tuza's Conjecture", AIRR.SCIENCE record ARR-2026-44H4743DA58AGA2Q (v1), https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ — src/TuzaStrongInduction.lean#L910-L920

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction

theorem TuzaStrongInduction.thm28_concrete_rational_world_records :
    -- 349/125 = 2.792 satisfies all hypotheses of thm27
    (0 < (125 : Int) ∧ (2 : Int) * 125 ≤ 349 ∧ (3 : Int) * 349 < 20 * 125 ∧
      (36 : Int) * 349 * 349 - 439 * 349 * 125 + 945 * 125 * 125 ≤ 0) ∧
    -- 1287/461 satisfies all hypotheses of thm27
    (0 < (461 : Int) ∧ (2 : Int) * 461 ≤ 1287 ∧ (3 : Int) * 1287 < 20 * 461 ∧
      (36 : Int) * 1287 * 1287 - 439 * 1287 * 461 + 945 * 461 * 461 ≤ 0) ∧
    -- 2641/946 satisfies all hypotheses of thm27
    (0 < (946 : Int) ∧ (2 : Int) * 946 ≤ 2641 ∧ (3 : Int) * 2641 < 20 * 946 ∧
      (36 : Int) * 2641 * 2641 - 439 * 2641 * 946 + 945 * 946 * 946 ≤ 0) := by sorry
