-- Prove2me | Theorems.hex_a2.hex_6d.Thm_Enumerate_stNamedOf
-- name    : Enumerate.stNamedOf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:37:22.234065+00:00
-- url     : https://prove2.me/theorems/a26d7ed4-a1d7-4677-a62c-f23ae675cb73
-- title:
--   Enumerate: st Named Of
-- statement:
--   **Lemma 4 as worded, with the list named, from its three parts**: the machine that prints the
--   list, «what the walk produces is that list», and the enumeration for every parameter that is large
--   enough: for every ε > 0 a constant M(ε) ≥ 1 and, for every 3-CNF φ on n variables, at most 2^{εn}
--   3-CNFs on the same variables, computed in time 2^{εn} times a polynomial in n, …
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Enumerate/Named.lean#L91-L107
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Enumerate/Named.lean#L91-L107

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_86.hex_f6.Def_Enumerate_Defs
import Definitions.hex_b7.hex_1c.Def_Enumerate_Enumeration
import Definitions.hex_ba.hex_8c.Def_SparsificationLemma_Mach_Full
import Definitions.hex_5e.hex_73.Def_SparsificationLemma_Mach_LemSparsification
import Definitions.hex_e1.hex_dc.Def_SparsificationLemma_Mach_Len
import Definitions.hex_85.hex_1f.Def_SparsificationLemma_Mach_Main
import Definitions.hex_c1.hex_0f.Def_UniformInK_Top_Leaves
import Definitions.hex_c1.hex_0f.Def_UniformInK_Top_Leaves
import Definitions.hex_3f.hex_52.Def_UniformInK_Top_Budget
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_6e.hex_32.Def_Enumerate_Named
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open Enumerate
open Finset Groundwork Groundwork.Prog Groundwork.Stepped Groundwork.Sparsify WidthK WidthK.Prog CountKSat CountKSatRate UniformInK PaddedDescent SparsificationLemma SparsificationLemma.Geo SparsificationLemma.Mach Turing

theorem Enumerate.stNamedOf : StNamedOf := by sorry
