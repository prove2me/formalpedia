-- Prove2me | Theorems.hex_a7.hex_eb.Thm_KloostermanWignerMagic_depolarizing_threshold_identity
-- name    : KloostermanWignerMagic.depolarizing_threshold_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:41:56.848078+00:00
-- url     : https://prove2.me/theorems/a7eb72f7-733b-5bca-a74b-41a55d96a48a
-- title:
--   Depolarizing threshold identity: Exact depolarizing negativity condition at (0, 0) for p = 3 mod 4:
-- statement:
--   Exact depolarizing negativity condition at (0, 0) for p = 3 mod 4:
--       (1 - eps)*(-1/p) + eps/p^2 < 0  <=>  eps*(p + 1) < p (cleared by p^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KloostermanWignerMagic.depolarizing_threshold_identity` from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L190-L194

theorem KloostermanWignerMagic.depolarizing_threshold_identity (p eps_num eps_den : Int) :
    (eps_den - eps_num) * (-p) + eps_num = eps_num * (p + 1) - p * eps_den := by sorry
