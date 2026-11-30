-- Prove2me | Theorems.hex_ac.hex_62.Thm_Exits_zero_lt_levelG
-- name    : Exits.zero_lt_levelG
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T05:33:14.436971+00:00
-- url     : https://prove2.me/theorems/ac6274e6-3611-4f5f-9d12-732a789e50e3
-- title:
--   Exits: zero lt level G
-- statement:
--   g_ℓ ≥ 1 (Section 8: «g_ℓ = 3K_ℓ⁸»).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Exits/Level.lean#L42-L42
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Exits/Level.lean#L42-L42

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_71.hex_a3.Def_Exits_AlgDefs
import Definitions.hex_d8.hex_64.Def_Eight_ViaGrouping_LevelEnd
import Definitions.hex_d2.hex_23.Def_Eight_ViaGrouping_GridPsi
import Definitions.hex_3a.hex_f4.Def_Eight_SecLevel_EStar
import Definitions.hex_aa.hex_6c.Def_Eight_SecPseudocode_Levels
import Definitions.hex_2b.hex_51.Def_ToTuring_Poly_Brute
import Mathlib.Tactic.Ring
import Definitions.hex_a0.hex_00.Def_Exits_Level
set_option autoImplicit false
section
section
open Exits
open Groundwork Groundwork.Prog Paper Eight Eight.SecNetworks Eight.ViaGrouping

theorem Exits.zero_lt_levelG (ℓ : ℕ) : 0 < levelG ℓ := by sorry
