-- Prove2me | Theorems.hex_54.hex_82.Thm_CountKSat_stRootCount
-- name    : CountKSat.stRootCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T19:53:04.106855+00:00
-- url     : https://prove2.me/theorems/5482e979-dada-4859-b504-039b8fc29661
-- title:
--   Count KSat: st Root Count
-- statement:
--   `cntN_root`, in the form of the interface.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSat/StepCount.lean#L156-L156
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CountKSat/StepCount.lean#L156-L156

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4b.hex_54.Def_CountKSat_Interfaces
import Definitions.hex_20.hex_83.Def_SparsifyWidthK_ProgMain
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Mathlib.Tactic.Tauto
import Definitions.hex_87.hex_3d.Def_CountKSat_StepCount
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
open CountKSat
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog
open StepCount

theorem CountKSat.stRootCount : StRootCount := by sorry
