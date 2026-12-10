-- Prove2me | Theorems.hex_9d.hex_ec.Thm_FiniteFreeOttoVillani_hermite_d3_centered_e2
-- name    : FiniteFreeOttoVillani.hermite_d3_centered_e2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:55:47.888506+00:00
-- url     : https://prove2.me/theorems/9dec4e2e-bd8f-5de5-90f9-39007107bd70
-- title:
--   Hermite d3 centered e2: (21) Exact d = 3 centered cubic discriminant identity:
-- statement:
--   (21) Exact d = 3 centered cubic discriminant identity:
--       for roots (l1, l2, l3) with l1 + l2 + l3 = 0 and l1^2 + l2^2 + l3^2 = 2 p,
--       e2 = l1*l2 + l1*l3 + l2*l3 = -p.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.hermite_d3_centered_e2` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L313-L329

theorem FiniteFreeOttoVillani.hermite_d3_centered_e2 (l1 l2 l3 p : Int)
    (hsum : l1 + l2 + l3 = 0)
    (hsq : l1 * l1 + l2 * l2 + l3 * l3 = 2 * p) :
    l1 * l2 + l1 * l3 + l2 * l3 = -p := by sorry
