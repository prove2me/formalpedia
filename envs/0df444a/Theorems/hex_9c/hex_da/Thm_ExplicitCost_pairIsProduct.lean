-- Prove2me | Theorems.hex_9c.hex_da.Thm_ExplicitCost_pairIsProduct
-- name    : ExplicitCost.pairIsProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:20:01.294554+00:00
-- url     : https://prove2.me/theorems/9cdae1c1-a7ec-4d78-9444-0f1f3b53b84d
-- title:
--   Explicit Cost: pair Is Product
-- statement:
--   **Ψ_{a,a'} is the product of the factors of the g straight edges between rows a and a' and of
--   A_{ι(q)}(x_q, y_q, u_q, v_q) over the g(g−1)/2 rectangles q with these two rows.**
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PatternPsi.lean#L124-L129
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PatternPsi.lean#L124-L129

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6b.hex_71.Def_CountedRecursion_GridLemmas
import Definitions.hex_a9.hex_eb.Def_ClauseBound_Alg_GridPresents
import Definitions.hex_86.hex_dc.Def_StepMachines_Prog_SidePresents
import Definitions.hex_0c.hex_dc.Def_Groundwork_Grid_RowNet
import Mathlib.Tactic
import Definitions.hex_92.hex_d4.Def_CountedRecursion_PatternPsi
set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet ClauseBound.Alg.GridPresents Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed

theorem ExplicitCost.pairIsProduct : PairIsProduct := by sorry
