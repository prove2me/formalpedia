-- Prove2me | Theorems.hex_8c.hex_2f.Thm_ExplicitCost_pLam_polyT
-- name    : ExplicitCost.pLam_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:03:24.8897+00:00
-- url     : https://prove2.me/theorems/8c2fca66-b3e3-4185-805b-744e5bbcb3b7
-- title:
--   Explicit Cost: p Lam poly T
-- statement:
--   The caller's λ is polynomial-time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolyQueries.lean#L48-L48
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedRecursion/PolyQueries.lean#L48-L48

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

theorem ExplicitCost.pLam_polyT : PolyT fun x => pLam (p x) := by sorry
