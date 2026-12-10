-- Prove2me | Theorems.hex_64.hex_7f.Thm_KloostermanWignerMagic_holder_vs_weil_denom_diff
-- name    : KloostermanWignerMagic.holder_vs_weil_denom_diff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:40:45.51385+00:00
-- url     : https://prove2.me/theorems/647f9c90-d33c-58e5-bcb5-9da0a94ffa0a
-- title:
--   Holder vs weil denom diff: Elementary check of the Weil-bound vs Hölder-bound leading coefficients:
-- statement:
--   Elementary check of the Weil-bound vs Hölder-bound leading coefficients:
--       (p^2 - 2p - 1)^2 / (4p^3 - 6p^2 - 6p - 2) vs (p^2 - 2p - 1) / (4*p):
--       In fact, 4*p^3 - 6*p^2 - 6*p - 2 < 4*p*(p^2 - 2*p - 1) holds for no p (diff is 2*p^2 - 2*p - 2 > 0),
--       Wait: verify exact difference:
--       (4*p^3 - 6*p^2 - 6*p - 2) - 4*p*(p^2 - 2*p - 1) = 2*(p^2 - p - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KloostermanWignerMagic.holder_vs_weil_denom_diff` from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L99-L107

theorem KloostermanWignerMagic.holder_vs_weil_denom_diff (p : Int) :
    (4 * p * p * p - 6 * p * p - 6 * p - 2) - 4 * p * (p * p - 2 * p - 1)
    = 2 * (p * p - p - 1) := by sorry
