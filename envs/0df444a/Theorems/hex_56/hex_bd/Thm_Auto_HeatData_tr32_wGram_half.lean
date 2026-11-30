-- Prove2me | Theorems.hex_56.hex_bd.Thm_Auto_HeatData_tr32_wGram_half
-- name    : Auto.HeatData.tr32_wGram_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T18:47:34.445534+00:00
-- url     : https://prove2.me/theorems/56bd91ed-cf54-4553-be98-077e26322238
-- title:
--   Heat Data: tr32 w Gram half
-- statement:
--   The Heat Data construction uses the tr32 w Gram half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L3816-L3820
-- source:
--   https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L3816-L3820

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

theorem Auto.HeatData.tr32_wGram_half (η : ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ] (Γ : Matrix κ κ ℂ)
    (B : Matrix ι κ ℂ) (f : ι → ℝ) :
    tr32 η Γ (wGram B (fun i => f i / 2)) = tr32 η Γ (wGram B f) / 2 := by sorry
