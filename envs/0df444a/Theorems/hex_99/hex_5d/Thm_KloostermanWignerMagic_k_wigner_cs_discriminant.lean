-- Prove2me | Theorems.hex_99.hex_5d.Thm_KloostermanWignerMagic_k_wigner_cs_discriminant
-- name    : KloostermanWignerMagic.k_wigner_cs_discriminant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:40:51.441053+00:00
-- url     : https://prove2.me/theorems/995d74c6-213e-5d50-a03d-ed8bb5f0dfbd
-- title:
--   K wigner cs discriminant: Exact discriminant factorization for the k-Wigner Cauchy-Schwarz quadratic:
-- statement:
--   Exact discriminant factorization for the k-Wigner Cauchy-Schwarz quadratic:
--       d^2*s^2 + 2*k*s + k - k*(d^2 - k)/d <= 0 has reduced discriminant
--       k^2 - d^2*k + d*k*(d^2 - k) = k*(d - 1)*(d^2 - k).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KloostermanWignerMagic.k_wigner_cs_discriminant` from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L111-L116

theorem KloostermanWignerMagic.k_wigner_cs_discriminant (d k : Int) :
    k * k - d * d * k + d * k * (d * d - k) = k * (d - 1) * (d * d - k) := by sorry
