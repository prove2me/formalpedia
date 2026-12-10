-- Prove2me | Theorems.hex_71.hex_03.Thm_KloostermanWignerMagic_kloosterman_wigner_sum_one
-- name    : KloostermanWignerMagic.kloosterman_wigner_sum_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:40:33.884537+00:00
-- url     : https://prove2.me/theorems/7103c3e7-f940-58a7-9d73-524a9bd09b20
-- title:
--   Kloosterman wigner sum one: Exact trace-1 normalization check for |chi_p> (cleared by p*(p-1)):
-- statement:
--   Exact trace-1 normalization check for |chi_p> (cleared by p*(p-1)):
--       When sum_{c != 0} K_p(c) = 1 (for p >= 3):
--       eps*(p - 1) - 2*eps*(p - 1) + eps*(p - 1)*(1) = 0? Wait:
--       Wait: sum_{c in F_p^x} K_p(c) = sum_{u != 0} (-1) = -(p - 1) for u+u^{-1} != 0,
--       and +(p - 1) for u = +-i when p = 1 mod 4!
--       Specifically: sum_{c != 0} K_p(c) = (p - 1)*eps + (-(p - 1) - ... )?
--       Verify the exact identity:
--         sum_{c in F_p^x} K_p(c) = p * #{u != 0 : u^2 = -1} - (p - 1) = p*(1 + eps) - (p - 1) = p*eps + 1!
--       Then total Wigner sum * p*(p - 1) = eps*(p - 1) - 2*eps*(p - 1) + eps*(p - 1)*(p*eps + 1)/(p - 1)?
--       Wait: off-axis has (p - 1) copies of each c, so total sum * p*(p - 1) is:
--       eps*(p - 1) - 2*eps*(p - 1) + (p - 1)*eps*(p*eps + 1) = (p - 1)*p*eps^2 = p*(p - 1)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KloostermanWignerMagic.kloosterman_wigner_sum_one` from `lean/KloostermanWignerMagic.lean` (`ARR-2026-0EPZG2197D827BB3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kloosterman Magic States, Exact Discrete Wigner Negativity Bounds, and Affine Blocking-Set Obstructions in Odd Prime Dimensions", AIRR.SCIENCE record ARR-2026-0EPZG2197D827BB3, https://airr.science/papers/ARR-2026-0EPZG2197D827BB3/ — lean/KloostermanWignerMagic.lean#L63-L79

theorem KloostermanWignerMagic.kloosterman_wigner_sum_one (p eps : Int) (heps : eps * eps = 1) :
    eps * (p - 1) - 2 * eps * (p - 1) + (p - 1) * eps * (p * eps + 1) = p * (p - 1) := by sorry
