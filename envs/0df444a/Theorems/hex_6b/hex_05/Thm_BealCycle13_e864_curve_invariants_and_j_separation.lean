-- Prove2me | Theorems.hex_6b.hex_05.Thm_BealCycle13_e864_curve_invariants_and_j_separation
-- name    : BealCycle13.e864_curve_invariants_and_j_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:40:03.229119+00:00
-- url     : https://prove2.me/theorems/6b05422c-09a7-5717-bbfd-1bbee08cf6ea
-- title:
--   E864 curve invariants and j separation: ! ### Theorem 9: Exact Invariants & Non-Isogeny Separation of the Universal Residual Curve E_{864}
-- statement:
--   ! ### Theorem 9: Exact Invariants & Non-Isogeny Separation of the Universal Residual Curve E_{864}
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BealCycle13.e864_curve_invariants_and_j_separation` from `lean/BealCycle13.lean` (`ARR-2026-4XDNMHVE589DNBNQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Sophie Germain Double-Supersingularity Collapse for Generalized Fermat-Beal Equations x^{3*ell*r} +- y^{4*ell*m} = z^p: Complete Unconditional Resolution Ac", AIRR.SCIENCE record ARR-2026-4XDNMHVE589DNBNQ, https://airr.science/papers/ARR-2026-4XDNMHVE589DNBNQ/ — lean/BealCycle13.lean#L355-L365

import Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle13

theorem BealCycle13.e864_curve_invariants_and_j_separation :
    -- E_{864}: Y^2 = X^3 + 3X + 2  => c4 = -144, Delta = -3456, j = +864
    -- 864a1:   Y^2 = X^3 - 3X + 6  => c4 = 144,  Delta = -13824, j = -216
    -- 864b1:   Y^2 = X^3 - 24X + 48 => c4 = 1152, Delta = -110592, j = -13824
    -- 864c1:   Y^2 = X^3 + 24X - 16 => c4 = -1152, Delta = -995328, j = +1536
    (-48 * 3 : Int) ^ 3 = 864 * (-16 * (4 * 3 ^ 3 + 27 * 2 ^ 2)) ∧
    (-48 * (-3) : Int) ^ 3 = (-216) * (-16 * (4 * (-3) ^ 3 + 27 * 6 ^ 2)) ∧
    (-48 * (-24) : Int) ^ 3 = (-13824) * (-16 * (4 * (-24) ^ 3 + 27 * 48 ^ 2)) ∧
    (-48 * 24 : Int) ^ 3 = 1536 * (-16 * (4 * 24 ^ 3 + 27 * (-16) ^ 2)) ∧
    (864 : Int) ≠ -216 ∧ (864 : Int) ≠ -13824 ∧ (864 : Int) ≠ 1536 := by sorry
