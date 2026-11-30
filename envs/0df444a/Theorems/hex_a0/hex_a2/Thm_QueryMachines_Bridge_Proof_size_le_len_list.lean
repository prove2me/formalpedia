-- Prove2me | Theorems.hex_a0.hex_a2.Thm_QueryMachines_Bridge_Proof_size_le_len_list
-- name    : QueryMachines.Bridge.Proof.size_le_len_list
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:58:22.420707+00:00
-- url     : https://prove2.me/theorems/a0a2510a-dd0d-4f10-9160-a556b06e3f63
-- title:
--   Proof: size le len list
-- statement:
--   If every entry of a list has size at most the length of its word, so has the list.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/Tables.lean#L69-L77
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/Tables.lean#L69-L77

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_8d.hex_a2.Def_CountedToPadded_Defs
import Definitions.hex_19.hex_0b.Def_ToTuring_Poly_IsPoly
import Definitions.hex_c5.hex_94.Def_PaddedDescent_F_FuelCert
import Definitions.hex_0c.hex_7b.Def_PaddedDescent_F_CertNet
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_48.hex_f3.Def_CountedToPadded_Tables
set_option autoImplicit false
section
section
open QueryMachines QueryMachines.Bridge QueryMachines.Bridge.Proof
open Groundwork Groundwork.Prog Groundwork.PolyT PaddedDescent.F ClauseBound.Alg Printed

theorem QueryMachines.Bridge.Proof.size_le_len_list {γ : Type} [Enc γ] [HasSize γ] (l : List γ) (h : ∀ a ∈ l, size a ≤ len a) : size l ≤ len l := by sorry
