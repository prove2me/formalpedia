-- Prove2me | Theorems.hex_5a.hex_a7.Thm_FD1D_V5_Dynamics_existsUnique_stationaryLaw
-- name    : FD1D.V5.Dynamics.existsUnique_stationaryLaw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:20:53.765051+00:00
-- url     : https://prove2.me/theorems/5aa7e28c-da6a-54d7-a073-3ac3425440b3
-- title:
--   Dynamics: exists Unique stationary Law
-- statement:
--   The Dynamics construction uses the exists Unique stationary Law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Energy.lean#L174-L185
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Energy.lean#L174-L185

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.existsUnique_stationaryLaw
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    ∃! μ : FiniteLaw (InventoryState (DyadicNode L) m),
      (kernel a ha hm).IsStationary μ := by sorry
