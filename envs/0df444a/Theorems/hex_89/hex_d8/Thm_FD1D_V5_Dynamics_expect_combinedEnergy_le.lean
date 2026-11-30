-- Prove2me | Theorems.hex_89.hex_d8.Thm_FD1D_V5_Dynamics_expect_combinedEnergy_le
-- name    : FD1D.V5.Dynamics.expect_combinedEnergy_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:47.170048+00:00
-- url     : https://prove2.me/theorems/89d8dfdc-640c-5946-97e5-4ac1a04d8572
-- title:
--   Dynamics: expect combined Energy le
-- statement:
--   The Dynamics construction uses the expect combined Energy le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Energy.lean#L89-L112
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Energy.lean#L89-L112

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.expect_combinedEnergy_le
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 2000 * (L : ℝ) ≤ a)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m)) :
    μ.expect (combinedEnergy a) ≤
      501 * a ^ 2 / (m : ℝ) ^ 2 +
        1000 * a *
          (μ.expect (stateDrift a) - μ.expect (stateRemainder a)) := by sorry
