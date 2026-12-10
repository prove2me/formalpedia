-- Prove2me | Theorems.hex_cc.hex_05.Thm_FiniteFreeOttoVillani_hwi_implies_lsi
-- name    : FiniteFreeOttoVillani.hwi_implies_lsi
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:57:04.848784+00:00
-- url     : https://prove2.me/theorems/cc057d83-da0d-5656-a8f4-46c5ea2e95a3
-- title:
--   Hwi implies lsi: (5) Exact Otto-Villani chain consistency: HWI implies LSI (maximizing 2 G W - kappa W^2 over W)
-- statement:
--   (5) Exact Otto-Villani chain consistency: HWI implies LSI (maximizing 2 G W - kappa W^2 over W).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.hwi_implies_lsi` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L79-L86

theorem FiniteFreeOttoVillani.hwi_implies_lsi (kappa dF G W : Int) (hk : 0 ≤ kappa)
    (hhwi : 2 * dF ≤ 2 * (G * W) - kappa * (W * W)) :
    2 * kappa * dF ≤ G * G := by sorry
