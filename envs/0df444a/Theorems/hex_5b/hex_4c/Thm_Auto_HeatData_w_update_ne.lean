-- Prove2me | Theorems.hex_5b.hex_4c.Thm_Auto_HeatData_w_update_ne
-- name    : Auto.HeatData.w_update_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T18:27:42.27581+00:00
-- url     : https://prove2.me/theorems/5b4cec37-1d16-4629-8884-829e29f08942
-- title:
--   Heat Data: w update ne
-- statement:
--   The Heat Data construction uses the w update ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L3193-L3195
-- source:
--   https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L3193-L3195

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

theorem Auto.HeatData.w_update_ne {v k : Fin 3} (hk : k ≠ v) (q : ℝ) :
    Hd.w (Function.update p v q) σ k = Hd.w p σ k := by sorry
