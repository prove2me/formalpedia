-- Prove2me | Theorems.hex_8f.hex_ce.Thm_KloostermanWignerMagic_weil_below_origin_for_p_ge_7
-- name    : KloostermanWignerMagic.weil_below_origin_for_p_ge_7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:42:04.026239+00:00
-- url     : https://prove2.me/theorems/8fceef7c-b034-5995-88f8-09a78b9b0e95
-- title:
--   Weil below origin for p ge 7: For every odd prime p >= 7, the Weil bound 2*sqrt(p)/(p*(p-1)) is strictly below 1/p,
-- statement:
--   For every odd prime p >= 7, the Weil bound 2*sqrt(p)/(p*(p-1)) is strictly below 1/p,
--       i.e., 4*p < (p - 1)^2, proving W(0,0) = -1/p is strictly the global minimum entry of W_{|chi_p>}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KloostermanWignerMagic.weil_below_origin_for_p_ge_7` from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L196-L202

theorem KloostermanWignerMagic.weil_below_origin_for_p_ge_7 (p : Int) (hp : 7 ≤ p) :
    4 * p < (p - 1) * (p - 1) := by sorry
