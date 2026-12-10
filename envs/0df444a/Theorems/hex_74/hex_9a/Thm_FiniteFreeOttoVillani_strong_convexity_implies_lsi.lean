-- Prove2me | Theorems.hex_74.hex_9a.Thm_FiniteFreeOttoVillani_strong_convexity_implies_lsi
-- name    : FiniteFreeOttoVillani.strong_convexity_implies_lsi
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:56:52.690171+00:00
-- url     : https://prove2.me/theorems/749aed96-e3f5-51bd-8b7c-0e66dc8e3012
-- title:
--   Strong convexity implies lsi: (2) Constructive Log-Sobolev (PL) inequality from kappa-strong convexity (kappa >= 0)
-- statement:
--   (2) Constructive Log-Sobolev (PL) inequality from kappa-strong convexity (kappa >= 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.strong_convexity_implies_lsi` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L49-L61

theorem FiniteFreeOttoVillani.strong_convexity_implies_lsi (kappa dF g w : Int)
    (hk : 0 ≤ kappa)
    (hconv : 2 * dF ≤ 2 * g * w - kappa * (w * w)) :
    2 * kappa * dF ≤ g * g := by sorry
