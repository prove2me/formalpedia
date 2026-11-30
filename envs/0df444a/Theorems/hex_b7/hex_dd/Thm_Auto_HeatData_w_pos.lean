-- Prove2me | Theorems.hex_b7.hex_dd.Thm_Auto_HeatData_w_pos
-- name    : Auto.HeatData.w_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T18:34:02.268545+00:00
-- url     : https://prove2.me/theorems/b7ddfd80-e983-48ef-b33a-c7a0d30545d2
-- title:
--   Heat Data: w pos
-- statement:
--   The Heat Data construction uses the w pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L3534-L3537
-- source:
--   https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L3534-L3537

module
public import Mathlib
public import Definitions.hex_68.hex_93.Def_Triangular_Defs
public import Definitions.hex_f5.hex_87.Def_Triangular_Auto_TriangularHT
set_option autoImplicit true
@[expose] public section
public section
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology
public section
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal
open Matrix MeasureTheory Filter Topology Real
open Auto
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Auto.HeatData
variable (Hd : HeatData ι) (p σ : Fin 3 → ℝ)
omit [Fintype ι] [DecidableEq ι]

theorem Auto.HeatData.w_pos (hh : 0 < Hd.h) {v : Fin 3} (hσ : 0 < σ v) (i : ι) : 0 < Hd.w p σ v i := by sorry
