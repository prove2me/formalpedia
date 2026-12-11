-- Prove2me | Theorems.hex_a0.hex_9a.Thm_WignerMomentMagic_sumSq_nonneg
-- name    : WignerMomentMagic.sumSq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:49:10.282126+00:00
-- url     : https://prove2.me/theorems/a09a53cb-1a11-505a-a503-e1d7004f6d33
-- title:
--   Sum Sq nonneg (ARR-2026-5CA40C20968DTR6V)
-- statement:
--   Formalized theorem `WignerMomentMagic.sumSq_nonneg` from **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L248-L254

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.sumSq_nonneg (as : List Int) : 0 ≤ sumSq as := by sorry
