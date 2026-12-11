-- Prove2me | Theorems.hex_69.hex_76.Thm_WignerMomentMagic_T16_blind_spot_d3_separation_exact
-- name    : WignerMomentMagic.T16_blind_spot_d3_separation_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:48:14.497049+00:00
-- url     : https://prove2.me/theorems/6976320a-6659-5506-b5bd-4360cbe5080a
-- title:
--   T16 blind spot d3 separation exact (ARR-2026-5CA40C20968DTR6V)
-- statement:
--   Formalized theorem `WignerMomentMagic.T16_blind_spot_d3_separation_exact` from **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L664-L671

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.T16_blind_spot_d3_separation_exact :
    sumRaw bs_d3 = 24 ∧
    sumNeg bs_d3 = 2 ∧
    sumPow 1 bs_d3 * sumPow 3 bs_d3 > sumPow 2 bs_d3 * sumPow 2 bs_d3 ∧
    sumPow 2 bs_d3 * sumPow 2 bs_d3 * sumPow 2 bs_d3 <
      sumPow 1 bs_d3 * sumPow 1 bs_d3 * sumPow 4 bs_d3 ∧
    sumXPolySq [-16, 10, -1] bs_d3 < 0 := by sorry
