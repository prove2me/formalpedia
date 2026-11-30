-- Prove2me | Theorems.hex_6d.hex_14.Thm_VariableBound_Net_SizeP_colD_eq
-- name    : VariableBound.Net.SizeP.colD_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:48:00.424466+00:00
-- url     : https://prove2.me/theorems/6d140635-a3ee-4c62-ab8e-6a3ea2fe10a5
-- title:
--   Size P: col D eq
-- statement:
--   load(E) as the number of the checks j < r that contain the clause number e.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/SizeP.lean#L86-L90
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/SizeP.lean#L86-L90

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6b.hex_9f.Def_VariableBound_Net_Tests
import Definitions.hex_1f.hex_2d.Def_VariableBound_Net_SizeB
import Definitions.hex_70.hex_50.Def_PaddedDescent_F_MarkDeg
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_89.hex_72.Def_VariableBound_Net_SizeP
import Theorems.hex_f6.hex_ab.Thm_Groundwork_PolyT_filter
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.filter
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open VariableBound VariableBound.Net VariableBound.Net.SizeP
open Groundwork Groundwork.Prog Finset
open PaddedDescent.F.Mark (Cl qv WfL occ)
variable {k g n Δ : ℕ} {D : Dat}

theorem VariableBound.Net.SizeP.colD_eq (e : ℕ) : colD D e = #((range D.2.length).filter fun j => e ∈ D.2.getD j []) := by sorry
