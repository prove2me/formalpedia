-- Prove2me | Theorems.hex_64.hex_69.Thm_UnitaryProducts_PaperProof_Spin_odd_step_power
-- name    : UnitaryProducts.PaperProof.Spin.odd_step_power
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:24.120448+00:00
-- url     : https://prove2.me/theorems/64690372-1f23-5a3c-b0d0-26aa0b749b31
-- title:
--   Spin: odd step power
-- statement:
--   Every odd power of the symmetric half-turn retains its axis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L981-L987
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L981-L987

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.odd_step_power (ε : ℝ) (k : ℕ) :
    step π ε ^ (2 * k + 1) = (-I) ^ (2 * k + 1) •
      xz (Real.cos ε) (-Real.sin ε) := by sorry
