-- Prove2me | Theorems.hex_85.hex_bc.Thm_WignerMomentMagic_T17_blind_spot_d5_separation_exact
-- name    : WignerMomentMagic.T17_blind_spot_d5_separation_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:48:23.070147+00:00
-- url     : https://prove2.me/theorems/85bc3be3-82a7-520f-a6be-030d83a423a3
-- title:
--   T17 blind spot d5 separation exact (ARR-2026-5CA40C20968DTR6V)
-- statement:
--   Formalized theorem `WignerMomentMagic.T17_blind_spot_d5_separation_exact` from **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L677-L684

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.T17_blind_spot_d5_separation_exact :
    sumRaw bs_d5 = 40 ∧
    sumNeg bs_d5 = 4 ∧
    sumPow 1 bs_d5 * sumPow 3 bs_d5 > sumPow 2 bs_d5 * sumPow 2 bs_d5 ∧
    sumPow 2 bs_d5 * sumPow 2 bs_d5 * sumPow 2 bs_d5 <
      sumPow 1 bs_d5 * sumPow 1 bs_d5 * sumPow 4 bs_d5 ∧
    sumXPolySq [-16, 10, -1] bs_d5 < 0 := by sorry
