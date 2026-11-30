-- Prove2me | Theorems.hex_ba.hex_d3.Thm_Eight_color_counts
-- name    : Eight.color_counts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T08:23:07.439384+00:00
-- url     : https://prove2.me/theorems/bad33e1a-0b93-4e25-90b3-a649f3166f0d
-- title:
--   Eight: color counts
-- statement:
--   The machine for colorings on a procedure E that is a parameter: the reader
--   `GraphProblems.readC k`, which makes (n·k in unary, the formula of the colorings), followed by one
--   call of E. If E serves for width max(k, 2) with the exponent δ/k, the machine returns the
--   number of satisfying assignments of the formula, in n·k + 1 bits, within c'·2^{δn} steps, c' = c·k^c +
--   c.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/Cor/Graph.lean#L91-L115
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/networks/Eight/Cor/Graph.lean#L91-L115

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c4.hex_35.Def_GraphProblemsStatement
import Definitions.hex_52.hex_7a.Def_PaperSentencesStatement
import Definitions.hex_86.hex_2d.Def_Eight_Cor_Defs
import Definitions.hex_65.hex_0a.Def_Eight_Level_End
import Definitions.hex_a2.hex_58.Def_WidthK_Top_Poly
import Definitions.hex_72.hex_33.Def_KSatStatement
import Definitions.hex_bc.hex_a8.Def_ToTuring_PolyT
import Definitions.hex_b3.hex_32.Def_ToTuring_Machine_EndTM
import Definitions.hex_df.hex_93.Def_WidthK_Top_EndLemmas
import Definitions.hex_12.hex_fd.Def_WidthK_Decode
import Definitions.hex_59.hex_b5.Def_SparsifyWidthK_DefsProg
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
import Definitions.hex_4b.hex_54.Def_CountKSat_Interfaces
import Definitions.hex_75.hex_6e.Def_CountKSat_EndLemmas
import Definitions.hex_2f.hex_44.Def_GraphProblems_Engine
import Definitions.hex_af.hex_13.Def_GraphProblems_Sized
import Definitions.hex_69.hex_d4.Def_GraphProblems_ColorTM
import Definitions.hex_f4.hex_16.Def_GraphProblems_Read
import Definitions.hex_e7.hex_49.Def_GraphProblems_Sets
import Definitions.hex_25.hex_f8.Def_GraphProblems_Color
import Definitions.hex_e9.hex_11.Def_GraphProblems_Blocks
import Definitions.hex_98.hex_ea.Def_GraphProblems_DomTree
import Definitions.hex_bf.hex_07.Def_GraphProblems_Cert
import Definitions.hex_be.hex_2d.Def_GraphProblems_SetTM
import Definitions.hex_b8.hex_19.Def_GraphProblems_Interfaces
import Definitions.hex_3c.hex_3c.Def_GraphProblems_Host
import Definitions.hex_88.hex_ef.Def_CountKSat_Walk
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Definitions.hex_bd.hex_59.Def_StepMachines_Prog_Sat
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_d4.hex_ec.Def_StepMachines_Prog_Decode
import Definitions.hex_22.hex_42.Def_WidthK_Top_Sat
import Definitions.hex_22.hex_42.Def_WidthK_Top_Sat
import Mathlib.Tactic
import Definitions.hex_8a.hex_7b.Def_Eight_Cor_Graph
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open Eight
open Groundwork Groundwork.Prog Groundwork.Stepped Paper CountKSat GraphProblems Finset Turing

theorem Eight.color_counts (hR1 : StRead1) (hSh : StShapeColor) (k : ℕ) (hk : 1 ≤ k) {δ : ℝ} {E : Stepped (List Unit × Fml) (List Bool)} {c : ℕ} (hc : Serves E (max k 2) (δ / k) c)
    (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ T : ℕ, (Stepped.mapIn (readC k) E).Runs (code G) T ((c * k ^ c + c) * (n + 2) ^ (c * k ^ c + c)) (SatK.binary (n * k) (cntN (n * k) (colorF k n (matrix G)))) ∧
      (T : ℝ) ≤ ((c * k ^ c + c : ℕ) : ℝ) * (2 : ℝ) ^ (δ * n) := by sorry
