-- Prove2me | Theorems.hex_76.hex_7f.Thm_VariableBound_Net_Tuples_sl_zero_back
-- name    : VariableBound.Net.Tuples.sl_zero_back
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:46:15.032913+00:00
-- url     : https://prove2.me/theorems/767f3e66-731a-49f2-944c-d00a827c17fc
-- title:
--   Tuples: sl zero back
-- statement:
--   The part Π₀ of the set put together from (S₀, S) is S₀.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Tuples.lean#L166-L179
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Tuples.lean#L166-L179

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_84.hex_64.Def_VariableBound_Net_Defs
import Definitions.hex_23.hex_47.Def_VariableBound_Net_Basic
import Mathlib.Tactic.Convert
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Definitions.hex_08.hex_32.Def_VariableBound_Net_Tuples
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
open VariableBound VariableBound.Net VariableBound.Net.Tuples
open Groundwork Groundwork.Prog Finset PaddedDescent.F VariableBound.Net.Basic
open PaddedDescent.F.Mark (Cl qv vio WfL occ)
open ClauseBound.ParityChecks (Vof)
variable {k n : ℕ} {D : Dat}

theorem VariableBound.Net.Tuples.sl_zero_back {r : ℕ} (S₀ : Finset (Fin D.1.length)) (S : Fin r → Finset (Fin D.1.length)) : sl D 0 0 (back D S₀ S) = S₀ := by sorry
