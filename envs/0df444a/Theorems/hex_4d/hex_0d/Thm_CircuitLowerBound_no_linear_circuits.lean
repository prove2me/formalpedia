-- Prove2me | Theorems.hex_4d.hex_0d.Thm_CircuitLowerBound_no_linear_circuits
-- name    : CircuitLowerBound.no_linear_circuits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T18:36:36.32556+00:00
-- url     : https://prove2.me/theorems/4d0d9fb7-f0d7-4c30-825c-058d176d1ac4
-- title:
--   Circuit Lower Bound: no linear circuits
-- statement:
--   The language is not decided by circuits of linear size.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Main.lean#L76-L134
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Main.lean#L76-L134

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_96.hex_55.Def_CircuitLowerBound_Interfaces
import Mathlib.Tactic
import Definitions.hex_1f.hex_1b.Def_CircuitLowerBound_Main
set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Groundwork Turing

theorem CircuitLowerBound.no_linear_circuits (hTab : StTab) (hCode : StCode) (hChain : StChain) (hV : StVars) (hG : StGreedy) (hAlg : StAlg) : ¬HasLinearCircuits L0 := by sorry
