-- Prove2me | Theorems.hex_6d.hex_83.Thm_Auto_HeatData_S_update_prev
-- name    : Auto.HeatData.S_update_prev
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T18:45:50.85983+00:00
-- url     : https://prove2.me/theorems/6d83ec67-cbaa-41cc-bf58-770c54c147fd
-- title:
--   Heat Data: S update prev
-- statement:
--   The Heat Data construction uses the S update prev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L3270-L3275
-- source:
--   https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L3270-L3275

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

theorem Auto.HeatData.S_update_prev (hh : 0 ≤ Hd.h) (hσ : ∀ k, 0 < σ k) (v : Fin 3) (q : ℝ) :
    Hd.S (Function.update p (v - 1) q) σ v = wGram (Hd.Bnext p σ v) (Hd.w p σ (v + 1)) + wGram
      (Hd.Bprev p σ v) (gweight Hd.u Hd.h (σ (v - 1)) q) := by sorry
