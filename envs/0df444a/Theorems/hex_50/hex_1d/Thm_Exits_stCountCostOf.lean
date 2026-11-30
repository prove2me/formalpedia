-- Prove2me | Theorems.hex_50.hex_1d.Thm_Exits_stCountCostOf
-- name    : Exits.stCountCostOf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T05:39:21.016883+00:00
-- url     : https://prove2.me/theorems/501db033-6f50-44ed-8130-458c1f4ba594
-- title:
--   Exits: st Count Cost Of
-- statement:
--   **Section 6, «Cost», for Count**: «So, with the preparation, Z is computed in time O(2^{δ'm})
--   plus a polynomial in n». From Lemma 1 for Network(ℓ), the polynomial-time steps of the algorithm of
--   Lemma 1, and the bound for Clique(ℓ).
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Exits/Count.lean#L51-L82
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Exits/Count.lean#L51-L82

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_71.hex_a3.Def_Exits_AlgDefs
import Definitions.hex_a0.hex_00.Def_Exits_Level
import Definitions.hex_1b.hex_54.Def_Eight_ViaGrouping_Count
import Definitions.hex_44.hex_21.Def_ToTuring_Poly_Comb
import Mathlib.Tactic.Positivity
import Definitions.hex_40.hex_6f.Def_Exits_Count
set_option autoImplicit false
section
section
open Exits
open Groundwork Groundwork.Prog Groundwork.Stepped Paper Eight Eight.SecNetworks Eight.ViaGrouping

theorem Exits.stCountCostOf : StCountCostOf := by sorry
