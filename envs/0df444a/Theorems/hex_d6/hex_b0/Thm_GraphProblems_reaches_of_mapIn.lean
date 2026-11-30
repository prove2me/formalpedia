-- Prove2me | Theorems.hex_d6.hex_b0.Thm_GraphProblems_reaches_of_mapIn
-- name    : GraphProblems.reaches_of_mapIn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:07:22.682196+00:00
-- url     : https://prove2.me/theorems/d6b03b8e-3a32-4b66-a319-c1cd98035df3
-- title:
--   Graph Problems: reaches of map In
-- statement:
--   The converse of `Stepped.mapIn_runs`.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/GraphProblems/Engine.lean#L71-L75
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/GraphProblems/Engine.lean#L71-L75

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_f6.hex_78.Def_CountKSatStatement
import Definitions.hex_4b.hex_54.Def_CountKSat_Interfaces
import Definitions.hex_bc.hex_a8.Def_ToTuring_PolyT
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_24.hex_d8.Def_CountKSat_Value
import Definitions.hex_87.hex_3d.Def_CountKSat_StepCount
import Definitions.hex_88.hex_ef.Def_CountKSat_Walk
import Definitions.hex_97.hex_51.Def_CountKSat_ProgC
import Definitions.hex_54.hex_c1.Def_CountKSat_Poly
import Definitions.hex_32.hex_c1.Def_CountKSat_Top_Count
import Definitions.hex_d5.hex_4e.Def_StepMachines_Prog_BruteE
import Definitions.hex_7d.hex_cf.Def_StepMachines_Prog_NetProg
import Definitions.hex_9f.hex_e0.Def_StepMachines_Prog_NetRun
import Definitions.hex_fa.hex_d4.Def_StepMachines_Prog_NetVal
import Definitions.hex_cd.hex_25.Def_StepMachines_Math_RebalanceArith
import Definitions.hex_a0.hex_b0.Def_StepMachines_Prog_GridLoop
import Definitions.hex_86.hex_dc.Def_StepMachines_Prog_SidePresents
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_07.hex_42.Def_StepMachines_Math_SparsifyCount
import Definitions.hex_c1.hex_21.Def_NetworkStatements
import Mathlib.Algebra.Polynomial.Coeff
import Definitions.hex_86.hex_b4.Def_ToTuring_Poly_Spec
import Definitions.hex_2b.hex_51.Def_ToTuring_Poly_Brute
import Definitions.hex_99.hex_c7.Def_ToTuring_Poly_NetFun
import Definitions.hex_e0.hex_c6.Def_ToTuring_Poly_Basic
import Definitions.hex_44.hex_04.Def_ToTuring_Poly_Range
import Definitions.hex_44.hex_21.Def_ToTuring_Poly_Comb
import Definitions.hex_cc.hex_b3.Def_ToTuring_Poly_GridSide
import Definitions.hex_3e.hex_d1.Def_ToTuring_Poly_Count
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_b3.hex_32.Def_ToTuring_Machine_EndTM
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
set_option autoImplicit false
section
section
open GraphProblems
open Groundwork Groundwork.Prog Groundwork.Stepped CountKSat

theorem GraphProblems.reaches_of_mapIn {α β γ : Type} {f : α → β} {M : Stepped β γ} {s : (Stepped.mapIn f M).σ} {t S : ℕ} {c : γ}
    (h : (Stepped.mapIn f M).Reaches S c s t) : M.Reaches S c s t := by sorry
