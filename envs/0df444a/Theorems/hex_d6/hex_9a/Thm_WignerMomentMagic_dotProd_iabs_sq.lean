-- Prove2me | Theorems.hex_d6.hex_9a.Thm_WignerMomentMagic_dotProd_iabs_sq
-- name    : WignerMomentMagic.dotProd_iabs_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:47:40.93293+00:00
-- url     : https://prove2.me/theorems/d69a1164-2fa2-5af3-824d-9eb86580db1f
-- title:
--   Dot Prod iabs sq (ARR-2026-5CA40C20968DTR6V)
-- statement:
--   Formalized theorem `WignerMomentMagic.dotProd_iabs_sq` from **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L503-L511

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.dotProd_iabs_sq (xs : List Int) :
    dotProd (xs.map iabs) (xs.map (fun x => x * x)) = sumPow 3 (xs.map iabs) := by sorry
