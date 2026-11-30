-- Prove2me | Theorems.hex_72.hex_4a.Thm_Csg_skirmishSafe_pre1
-- name    : Csg.skirmishSafe_pre1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T23:00:01.92626+00:00
-- url     : https://prove2.me/theorems/724a3d3f-ac97-4220-8626-276b3601c1dc
-- title:
--   Csg: skirmish Safe pre1
-- statement:
--   **The payoff.** `skirmishSafe` is a pre-fixed point of `Pre1`: from `hide`, staying put
--       (`.hide`) keeps every sniper response inside `safe`; from `home`, *any* soldier move does,
--       since `skirmishK_support_home` lands back at `hide ∈ safe` unconditionally regardless of the
--       joint move.
--
--   Source: https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/SkirmishProperties.lean#L200-L218
-- source:
--   https://github.com/gabrielhrs/markovgames/blob/1814771f360f11f8486c30bee81106dcf0b1a524/Csg/SkirmishProperties.lean#L200-L218

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
set_option autoImplicit true
open Csg

theorem Csg.skirmishSafe_pre1 : skirmishSafe ⊆ skirmishCSG.Pre1 skirmishSafe := by sorry
