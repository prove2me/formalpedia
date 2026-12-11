-- Prove2me | Theorems.hex_a5.hex_e0.Thm_WignerMomentMagic_sq_nonneg
-- name    : WignerMomentMagic.sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:46:03.492059+00:00
-- url     : https://prove2.me/theorems/a5e07ec7-d777-5382-a355-a4e179d503ed
-- title:
--   Sq nonneg: Helper: every integer square is nonnegative (purely constructive, 0 Classical.choice)
-- statement:
--   Helper: every integer square is nonnegative (purely constructive, 0 Classical.choice).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WignerMomentMagic.sq_nonneg` from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L56-L60

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.sq_nonneg (a : Int) : 0 ≤ a * a := by sorry
