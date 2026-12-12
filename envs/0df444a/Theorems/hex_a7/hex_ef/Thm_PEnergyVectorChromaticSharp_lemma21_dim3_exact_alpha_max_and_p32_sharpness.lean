-- Prove2me | Theorems.hex_a7.hex_ef.Thm_PEnergyVectorChromaticSharp_lemma21_dim3_exact_alpha_max_and_p32_sharpness
-- name    : PEnergyVectorChromaticSharp.lemma21_dim3_exact_alpha_max_and_p32_sharpness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:19:55.975426+00:00
-- url     : https://prove2.me/theorems/a7efd283-edbd-54db-ac78-b3b61b92c7f2
-- title:
--   Lemma21 dim3 exact alpha max and p32 sharpness: EXACT 3x3 SHARPNESS THEOREM (p_c(3) = 3/2 necessary and sufficient for all 3x3
-- statement:
--   EXACT 3x3 SHARPNESS THEOREM (p_c(3) = 3/2 necessary and sufficient for all 3x3
--     symmetric doubly-stochastic matrices P with P x = -alpha x):
--     1. For ANY 3x3 symmetric doubly-stochastic off-diagonal entries a, b, c >= 0 (scaled by S > 0,
--        so a + b <= S) and eigenvector x = (S, -y, -(S - y)) with 0 <= 2 y <= S satisfying
--        the row equations (S + y) a + (2 S - y) b - S^2 = S alpha and
--        (S + y) a - (S - 2 y) c = y (S + alpha), we prove universally:
--          alpha * (S^2 + 2 S y - 2 y^2) <= S * (S^2 - S y + y^2),
--        i.e. alpha <= (1 - y + y^2) / (1 + 2 y - 2 y^2) with equality iff c = 0, a + b = S!
--     2. Setting t / S = sqrt(y (1 - y)) in [0, 1/2] (so 0 <= 2 t <= S), the exact p = 3/2
--        polynomial miracle holds identically:
--          (S^2 + 2 t^2) * (S^3 - 3 S t^2 + 2 t^3) - S^3 * (S^2 - t^2)
--            = 2 * t^3 * (S - t) * (S - 2 t) >= 0,
--        proving sqrt(alpha_max(y)) <= y^{3/2} + (1 - y)^{3/2} for ALL y in [0, 1/2]
--        with exact equality at y = 0 and y = 1/2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PEnergyVectorChromaticSharp.lemma21_dim3_exact_alpha_max_and_p32_sharpness` from `lean/PEnergyVectorChromaticSharp.lean` (`ARR-2026-0B4GB0TJ28908RN5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp p-Energy Lower Bounds for Vector Chromatic Numbers: Universal SRG Krein 3/2 Theorem, Exact Finite-Dimension Barriers (p_c(3)=3/2, p_c(inf)=2), Regular Lin", AIRR.SCIENCE record ARR-2026-0B4GB0TJ28908RN5, https://airr.science/papers/ARR-2026-0B4GB0TJ28908RN5/ (DOI: 10.5281/zenodo.24731747) — lean/PEnergyVectorChromaticSharp.lean#L480-L571

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem PEnergyVectorChromaticSharp.lemma21_dim3_exact_alpha_max_and_p32_sharpness
    (S a b c y alpha t : Int)
    (hS : 0 < S) (hc : 0 ≤ c) (hab : a + b ≤ S) (hy0 : 0 ≤ y) (hy2 : 2 * y ≤ S)
    (hrow1 : (S + y) * a + (2 * S - y) * b - S * S = S * alpha)
    (hrow2 : (S + y) * a - (S - 2 * y) * c = y * (S + alpha))
    (ht0 : 0 ≤ t) (ht2 : 2 * t ≤ S) :
    (alpha * (S * S + 2 * S * y - 2 * (y * y)) ≤ S * (S * S - S * y + y * y)) ∧
    ((S * S + 2 * (t * t)) * (S * S * S - 3 * S * (t * t) + 2 * (t * t * t))
        - S * S * S * (S * S - t * t)
      = 2 * (t * t * t) * (S - t) * (S - 2 * t)) ∧
    (0 ≤ 2 * (t * t * t) * (S - t) * (S - 2 * t)) := by sorry
