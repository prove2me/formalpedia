-- Prove2me | Theorems.hex_96.hex_5c.Thm_TunnellMap_Examples41_targetRoster_41_orbit_unique
-- name    : TunnellMap.Examples41.targetRoster_41_orbit_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:26:07.633807+00:00
-- url     : https://prove2.me/theorems/965cba2d-f240-51ab-a0b0-ce7bf10b4fa8
-- title:
--   Examples41: target Roster 41 orbit unique
-- statement:
--   **Every residual target orbit is represented exactly once** by the four
--   entries of the target roster.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L160-L165
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Representations.lean#L160-L165

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.targetRoster_41_orbit_unique
    (q : (aResidualInvolution 41 (by norm_num)).Orbit) :
    ∃! y : AResidual 41, y ∈ [t1, t2, t3, t4] ∧
      (aResidualInvolution 41 (by norm_num)).orbit y = q := by sorry
