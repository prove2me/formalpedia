-- Prove2me | Theorems.hex_77.hex_a6.Thm_WignerMomentMagic_sumPow1_iabs
-- name    : WignerMomentMagic.sumPow1_iabs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:47:28.016378+00:00
-- url     : https://prove2.me/theorems/77a61a46-8b35-521c-9c56-ea8ca8d0a759
-- title:
--   Sum Pow1 iabs (ARR-2026-5CA40C20968DTR6V)
-- statement:
--   Formalized theorem `WignerMomentMagic.sumPow1_iabs` from **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L489-L492

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.sumPow1_iabs (xs : List Int) : sumPow 1 (xs.map iabs) = sumAbs xs := by sorry
