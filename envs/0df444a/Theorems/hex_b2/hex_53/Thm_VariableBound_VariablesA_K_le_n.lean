-- Prove2me | Theorems.hex_b2.hex_53.Thm_VariableBound_VariablesA_K_le_n
-- name    : VariableBound.VariablesA.K_le_n
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T23:49:26.886225+00:00
-- url     : https://prove2.me/theorems/b2537334-2f72-4dc1-82cf-b520402d3fa9
-- title:
--   Variables A: K le n
-- statement:
--   K_ℓ ≤ n at the level ℓ of n.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Printed/VariablesA/Level.lean#L77-L78
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Printed/VariablesA/Level.lean#L77-L78

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_22.hex_01.Def_VariableBound_Printed_ThmVariablesADefs
import Definitions.hex_70.hex_6d.Def_ClauseBound_TopN_Defs
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Definitions.hex_d2.hex_dc.Def_VariableBound_Printed_VariablesA_Level
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open VariableBound VariableBound.VariablesA
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.TopN ClauseBound.TopN.Arith MainTheoremForms
variable {Idx : Type} [Enc Idx] {S : Solver Idx} {e : ℕ → ℝ} {C₀ : ℕ} (Q : S.Seq e C₀)

theorem VariableBound.VariablesA.K_le_n {n l : ℕ} (h : IsLevel S Q n l) : S.K (Q.idx l) ≤ n := by sorry
