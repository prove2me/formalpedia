-- Prove2me | Theorems.hex_cf.hex_67.Thm_Auto_HeatData_Pnext_pred_eq
-- name    : Auto.HeatData.Pnext_pred_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T18:46:39.770637+00:00
-- url     : https://prove2.me/theorems/cf67a977-1f55-46f5-8fd2-69dd15627d8e
-- title:
--   Heat Data: Pnext pred eq
-- statement:
--   The Heat Data construction uses the Pnext pred eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L3563-L3568
-- source:
--   https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L3563-L3568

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

theorem Auto.HeatData.Pnext_pred_eq (hh : 0 < Hd.h) {v : Fin 3} (hσ : 0 < σ v) :
    Hd.Pnext p σ (v - 1) = Hd.W p σ (v - 1) * Hd.N p σ v * (Hd.W p σ (v - 1))ᴴ := by sorry
