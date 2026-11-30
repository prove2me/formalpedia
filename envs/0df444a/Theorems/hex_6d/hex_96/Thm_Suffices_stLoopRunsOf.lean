-- Prove2me | Theorems.hex_6d.hex_96.Thm_Suffices_stLoopRunsOf
-- name    : Suffices.stLoopRunsOf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T05:29:17.224865+00:00
-- url     : https://prove2.me/theorems/6d9618c6-0c18-452a-9b24-4b4268c7895d
-- title:
--   Suffices: st Loop Runs Of
-- statement:
--   **The run of lines 1 to 4 of Algorithm 1**, from the walk that halts at the first leaf that
--   passes: «for each Φ in the list that Lemma 4 computes from φ and ε do» (line 2), the test Count(Φ) >
--   0 in place of the paper's line 3, which counts.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Suffices/Loop.lean#L54-L94
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Suffices/Loop.lean#L54-L94

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_0d.hex_02.Def_Suffices_Sizes
import Definitions.hex_3d.hex_6b.Def_Exits_Runs
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_b4.hex_9f.Def_Suffices_Loop
set_option autoImplicit false
section
section
open Suffices
open Groundwork Groundwork.Prog Groundwork.Stepped CountKSat Paper SparsificationLemma Enumerate Exits
open Groundwork.Sparsify (leaves)

theorem Suffices.stLoopRunsOf : StLoopRunsOf := by sorry
