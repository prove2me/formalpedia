-- Prove2me | Theorems.hex_9c.hex_c4.Thm_WignerMomentMagic_deg2_pointwise_expand
-- name    : WignerMomentMagic.deg2_pointwise_expand
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:47:21.976376+00:00
-- url     : https://prove2.me/theorems/9cc4eb92-9124-5f6b-bddc-e0368697d2df
-- title:
--   Deg2 pointwise expand: Helper identity for expanding x*(v0 + x*(v1 + x*v2))^2
-- statement:
--   Helper identity for expanding x*(v0 + x*(v1 + x*v2))^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WignerMomentMagic.deg2_pointwise_expand` from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L427-L468

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.deg2_pointwise_expand (v0 v1 v2 x : Int) :
    x * ((v0 + x * (v1 + x * v2)) * (v0 + x * (v1 + x * v2))) =
      v0 * v0 * x +
      2 * v0 * v1 * (x * x) +
      (v1 * v1 + 2 * v0 * v2) * (x * (x * x)) +
      2 * v1 * v2 * (x * (x * (x * x))) +
      v2 * v2 * (x * (x * (x * (x * x)))) := by sorry
