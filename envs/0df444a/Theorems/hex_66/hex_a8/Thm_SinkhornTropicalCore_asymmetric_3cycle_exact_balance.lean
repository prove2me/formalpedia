-- Prove2me | Theorems.hex_66.hex_a8.Thm_SinkhornTropicalCore_asymmetric_3cycle_exact_balance
-- name    : SinkhornTropicalCore.asymmetric_3cycle_exact_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:05:45.487846+00:00
-- url     : https://prove2.me/theorems/66a8cf99-3117-5eea-b639-20453fc95772
-- title:
--   Asymmetric 3cycle exact balance: Theorem 8 (Exact 3-Cycle Tropical Mean Balancing):
-- statement:
--   Theorem 8 (Exact 3-Cycle Tropical Mean Balancing):
--       For an asymmetric 3-cycle with weights `w₁, w₂, w₃` and cycle sum `W = w₁ + w₂ + w₃`,
--       setting `3 f₁ = 0`, `3 f₂ = W - 3 w₁`, `3 f₃ = 2 W - 3 w₁ - 3 w₂` makes all three
--       scaled reduced costs identically equal to `W` (mean `W / 3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SinkhornTropicalCore.asymmetric_3cycle_exact_balance` from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L305-L316

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.asymmetric_3cycle_exact_balance (w1 w2 w3 : Int) :
    let W := w1 + w2 + w3
    let f1 : Int := 0
    let f2 : Int := W - 3 * w1
    let f3 : Int := 2 * W - 3 * w1 - 3 * w2
    3 * w1 - f1 + f2 = W ∧ 3 * w2 - f2 + f3 = W ∧ 3 * w3 - f3 + f1 = W := by sorry
