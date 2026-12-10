-- Prove2me | Theorems.hex_65.hex_d8.Thm_KloostermanWignerMagic_sidon_fourth_moment_count
-- name    : KloostermanWignerMagic.sidon_fourth_moment_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:41:51.514679+00:00
-- url     : https://prove2.me/theorems/65d8dcb3-9de7-5136-8df2-b8cf628a84ec
-- title:
--   Sidon fourth moment count: Exact Sidon-set 4th-moment counting identity: |S|^2 + |S|*(|S| - 1) = |S|*(2*|S| - 1)
-- statement:
--   Exact Sidon-set 4th-moment counting identity: |S|^2 + |S|*(|S| - 1) = |S|*(2*|S| - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KloostermanWignerMagic.sidon_fourth_moment_count` from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L183-L186

theorem KloostermanWignerMagic.sidon_fourth_moment_count (s : Int) :
    s * s + s * (s - 1) = s * (2 * s - 1) := by sorry
