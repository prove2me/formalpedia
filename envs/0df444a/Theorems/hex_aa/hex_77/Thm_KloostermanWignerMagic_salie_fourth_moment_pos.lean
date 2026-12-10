-- Prove2me | Theorems.hex_aa.hex_77.Thm_KloostermanWignerMagic_salie_fourth_moment_pos
-- name    : KloostermanWignerMagic.salie_fourth_moment_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:42:15.591295+00:00
-- url     : https://prove2.me/theorems/aa7777e6-dad8-5e7c-9727-2d165a12a965
-- title:
--   Salie fourth moment pos: Exact Salié 4th-moment polynomial 2*p^3 - 3*p^2 - 3*p - 1 > 0 for all p >= 3
-- statement:
--   Exact Salié 4th-moment polynomial 2*p^3 - 3*p^2 - 3*p - 1 > 0 for all p >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KloostermanWignerMagic.salie_fourth_moment_pos` from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L83-L91

theorem KloostermanWignerMagic.salie_fourth_moment_pos (p : Int) (hp : 3 ≤ p) :
    0 < 2 * p * p * p - 3 * p * p - 3 * p - 1 := by sorry
