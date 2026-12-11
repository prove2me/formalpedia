-- Prove2me | Theorems.hex_57.hex_4e.Thm_WignerMomentMagic_doubleSumXDiffSq_expand
-- name    : WignerMomentMagic.doubleSumXDiffSq_expand
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:49:28.306534+00:00
-- url     : https://prove2.me/theorems/574ea2b8-4e64-51f5-9b96-a1c5090f7dfe
-- title:
--   Double Sum XDiff Sq expand (ARR-2026-5CA40C20968DTR6V)
-- statement:
--   Formalized theorem `WignerMomentMagic.doubleSumXDiffSq_expand` from **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L362-L373

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.doubleSumXDiffSq_expand (ys xs : List Int) :
    doubleSumXDiffSq ys xs =
      sumPow 3 ys * sumPow 1 xs - 2 * (sumPow 2 ys * sumPow 2 xs) + sumPow 1 ys * sumPow 3 xs := by sorry
