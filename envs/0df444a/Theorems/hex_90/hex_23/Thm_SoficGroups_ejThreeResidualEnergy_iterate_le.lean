-- Prove2me | Theorems.hex_90.hex_23.Thm_SoficGroups_ejThreeResidualEnergy_iterate_le
-- name    : SoficGroups.ejThreeResidualEnergy_iterate_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:21.748479+00:00
-- url     : https://prove2.me/theorems/902367fb-1c51-4db9-8253-9f0b3a51ab4f
-- title:
--   SoficGroups.ejThreeResidualEnergy_iterate_le
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open Filter Topology
variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
variable (V : Fin 3 → Submodule ℂ H)
  [∀ i, (V i).HasOrthogonalProjection]

theorem SoficGroups.ejThreeResidualEnergy_iterate_le
    (δ : ℝ) (hδ : δ ≤ 3)
    (hgap : ∀ x : H,
      δ * ejThreeResidualEnergy V x ≤ ‖ejThreeResidualMap V x‖ ^ 2)
    (x : H) (n : ℕ) :
    ejThreeResidualEnergy V
        (((ejThreeProjectionAverage V : H → H)^[n]) x) ≤
      (1 - δ / 3) ^ n * ejThreeResidualEnergy V x := by sorry
