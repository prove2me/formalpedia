-- Prove2me | Theorems.hex_cd.hex_d8.Thm_WignerMomentMagic_pairwiseXDiffSq_expand
-- name    : WignerMomentMagic.pairwiseXDiffSq_expand
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:47:07.454635+00:00
-- url     : https://prove2.me/theorems/cdd89322-7d97-5711-9cd4-9773a3357eb3
-- title:
--   Pairwise XDiff Sq expand (ARR-2026-5CA40C20968DTR6V)
-- statement:
--   Formalized theorem `WignerMomentMagic.pairwiseXDiffSq_expand` from **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L337-L360

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.pairwiseXDiffSq_expand (y : Int) (xs : List Int) :
    pairwiseXDiffSq y xs =
      y * y * y * sumPow 1 xs - 2 * (y * y) * sumPow 2 xs + y * sumPow 3 xs := by sorry
