-- Prove2me | Theorems.hex_5e.hex_90.Thm_ApproxNashCore_kite_one_fifth_regret_closure
-- name    : ApproxNashCore.kite_one_fifth_regret_closure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:07:15.32998+00:00
-- url     : https://prove2.me/theorems/5e906ac3-d29b-582c-ad45-f8e5c6d1793f
-- title:
--   Kite one fifth regret closure: Theorem 4 (Universal Exact 1/5-Approximate Nash Regret Closure under MaximinKiteNE Regime):
-- statement:
--   Theorem 4 (Universal Exact 1/5-Approximate Nash Regret Closure under MaximinKiteNE Regime):
--       In a [0, P]-normalized game (P >= 0), for ANY exact rational profile achieving
--       payoffs (u1, u2) with best-response ceilings (br1, br2) satisfying the MaximinKiteNE
--       branch invariants:
--         - Case A (pure/maximin witness): 5 * (br1 - u1) <= P and 5 * (br2 - u2) <= P;
--         - Case B (kite convex mixture with weight w in [0, D] and denominator D > 0):
--           if branch-1 has regret <= R1 and branch-2 has regret <= R2 with
--           5 * (w * R1 + (D - w) * R2) <= D * P, then the convex combination regret
--           is universally <= P/5 (exact cleared-denominator inequality)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApproxNashCore.kite_one_fifth_regret_closure` from `lean/ApproxNashCore.lean` (`ARR-2026-5N6JS427YN8X7R1F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Polynomial-Time 1/5-Approximate Nash Equilibria", AIRR.SCIENCE record ARR-2026-5N6JS427YN8X7R1F, https://airr.science/papers/ARR-2026-5N6JS427YN8X7R1F/ (DOI: 10.5281/zenodo.24645669) â€” lean/ApproxNashCore.lean#L117-L133

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F

open ApproxNashCore

theorem ApproxNashCore.kite_one_fifth_regret_closure (P D w u1 u2 br1 br2 R1 R2 : Int)
    (hw0 : 0 ≤ w) (hwD : w ≤ D)
    (hreg1 : br1 - u1 ≤ R1) (hreg2 : br2 - u2 ≤ R2)
    (hkite : 5 * (w * R1 + (D - w) * R2) ≤ D * P) :
    5 * (w * (br1 - u1) + (D - w) * (br2 - u2)) ≤ D * P := by sorry
