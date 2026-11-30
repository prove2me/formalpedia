-- Prove2me | Theorems.hex_4e.hex_2c.Thm_ExplicitCost_labelLength_unary
-- name    : ExplicitCost.labelLength_unary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T09:22:57.352825+00:00
-- url     : https://prove2.me/theorems/4e2c33c9-7245-481b-a11d-cc2662af990c
-- title:
--   Explicit Cost: label Length unary
-- statement:
--   L can be written in unary in polynomial time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ExplicitCost/GroupingPoly.lean#L88-L90
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ExplicitCost/GroupingPoly.lean#L88-L90

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_01.hex_c5.Def_ExplicitCost_GroupingDefs
import Definitions.hex_cf.hex_e5.Def_ExplicitCost_Poly
import Definitions.hex_27.hex_15.Def_Exits_Poly
import Definitions.hex_1a.hex_bb.Def_QueryMachines_Poly
import Definitions.hex_0c.hex_7b.Def_PaddedDescent_F_CertNet
import Mathlib.Tactic
import Definitions.hex_67.hex_9d.Def_ExplicitCost_GroupingPoly
set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed PaddedDescent.F.CertNet
variable {α : Type} [Enc α]

theorem ExplicitCost.labelLength_unary {c : α → GroupingInput} (hc : PolyT c) : Unary fun t => labelLength (c t) := by sorry
