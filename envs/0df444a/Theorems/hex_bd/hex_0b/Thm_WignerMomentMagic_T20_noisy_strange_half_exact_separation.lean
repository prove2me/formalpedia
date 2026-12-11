-- Prove2me | Theorems.hex_bd.hex_0b.Thm_WignerMomentMagic_T20_noisy_strange_half_exact_separation
-- name    : WignerMomentMagic.T20_noisy_strange_half_exact_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:48:40.233427+00:00
-- url     : https://prove2.me/theorems/bd0b9d53-cb31-5322-b4f2-ff481693a3fd
-- title:
--   T20 noisy strange half exact separation (ARR-2026-5CA40C20968DTR6V)
-- statement:
--   Formalized theorem `WignerMomentMagic.T20_noisy_strange_half_exact_separation` from **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L710-L715

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.T20_noisy_strange_half_exact_separation :
    sumRaw rho1_half = 36 ∧
    sumNeg rho1_half = 4 ∧
    sumPow 2 rho1_half * sumPow 2 rho1_half > sumPow 1 rho1_half * sumPow 3 rho1_half ∧
    sumPow 4 rho1_half * sumPow 4 rho1_half < sumPow 2 rho1_half * sumPow 6 rho1_half := by sorry
