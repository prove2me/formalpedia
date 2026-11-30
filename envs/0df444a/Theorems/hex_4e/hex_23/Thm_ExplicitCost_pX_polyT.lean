-- Prove2me | Theorems.hex_4e.hex_23.Thm_ExplicitCost_pX_polyT
-- name    : ExplicitCost.pX_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:03:45.509516+00:00
-- url     : https://prove2.me/theorems/4e232589-c6f5-431e-9428-d00893785867
-- title:
--   Explicit Cost: p X poly T
-- statement:
--   The number of the grouping is read off.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolyQueries.lean#L58-L58
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolyQueries.lean#L58-L58

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_98.hex_41.Def_CountedRecursion_PolyLists
import Mathlib.Tactic
import Definitions.hex_98.hex_09.Def_CountedRecursion_PolyQueries
set_option autoImplicit false
section
section
open ExplicitCost
open Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.CertGridG Eight Eight.SecNetworks QueryMachines Printed
variable {α : Type} [Enc α]
variable {p : α → Parent} (hp : PolyT p)
include hp

theorem ExplicitCost.pX_polyT : PolyT fun x => pX (p x) := by sorry
