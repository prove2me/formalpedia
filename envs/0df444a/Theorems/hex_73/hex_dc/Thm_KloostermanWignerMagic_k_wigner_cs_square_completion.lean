-- Prove2me | Theorems.hex_73.hex_dc.Thm_KloostermanWignerMagic_k_wigner_cs_square_completion
-- name    : KloostermanWignerMagic.k_wigner_cs_square_completion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:40:57.88402+00:00
-- url     : https://prove2.me/theorems/73dc98bf-087c-530f-b8c5-fc3ccb3fac2a
-- title:
--   K wigner cs square completion: Exact completion of the square for the k-Wigner Cauchy-Schwarz inequality (cleared by d):
-- statement:
--   Exact completion of the square for the k-Wigner Cauchy-Schwarz inequality (cleared by d):
--       d*(d^2 - k)*s^2 + d*k*(1 + s)^2 - k*(d^2 - k)
--       = ((d^2*s + k)^2 - k*(d - 1)*(d^2 - k)) / d  (verified cleared by d:).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KloostermanWignerMagic.k_wigner_cs_square_completion` from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L118-L124

theorem KloostermanWignerMagic.k_wigner_cs_square_completion (d k s : Int) :
    d * (d * (d * d - k) * s * s + d * k * (1 + s) * (1 + s) - k * (d * d - k))
    = (d * d * s + k) * (d * d * s + k) - k * (d - 1) * (d * d - k) := by sorry
