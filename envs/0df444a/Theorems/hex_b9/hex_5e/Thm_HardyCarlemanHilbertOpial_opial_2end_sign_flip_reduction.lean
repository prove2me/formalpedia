-- Prove2me | Theorems.hex_b9.hex_5e.Thm_HardyCarlemanHilbertOpial_opial_2end_sign_flip_reduction
-- name    : HardyCarlemanHilbertOpial.opial_2end_sign_flip_reduction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:40:02.39765+00:00
-- url     : https://prove2.me/theorems/b95efbe7-4469-52c7-9f7f-71ff039ebdc6
-- title:
--   Opial 2end sign flip reduction: **Theorem 25** (`opial_2end_sign_flip_reduction`):
-- statement:
--   **Theorem 25** (`opial_2end_sign_flip_reduction`):
--       Universal edge-level sign-flip reduction lemma for ANY `2C = num/den ≥ 1` (i.e. `num ≥ den > 0`,
--       cleared by `den`): replacing any signed sequence `x` by `y = |x|` never increases the
--       two-endpoint midpoint Opial excess `num * (x_k - x_{k-1})^2 - den * (|x_{k-1}| + |x_k|)*|x_k - x_{k-1}|`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HardyCarlemanHilbertOpial.opial_2end_sign_flip_reduction` from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1120-L1205

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.opial_2end_sign_flip_reduction (num den a b : Int) (hden : 0 < den) (hC : den ≤ num) :
    num * (((b.natAbs : Int) - (a.natAbs : Int)) ^ 2)
        - den * ((a.natAbs : Int) + (b.natAbs : Int))
              * (((b.natAbs : Int) - (a.natAbs : Int)).natAbs : Int)
      ≤ num * (b - a) ^ 2
        - den * ((a.natAbs : Int) + (b.natAbs : Int)) * ((b - a).natAbs : Int) := by sorry
