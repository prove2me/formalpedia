-- Prove2me | Theorems.hex_d4.hex_11.Thm_Auto_add_smul_one_sub_posSemidef
-- name    : Auto.add_smul_one_sub_posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T18:22:47.560572+00:00
-- url     : https://prove2.me/theorems/d4117654-d11c-4116-a24e-8fef39001dde
-- title:
--   Auto: add smul one sub pos Semidef
-- statement:
--   The Auto construction uses the add smul one sub pos Semidef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L1327-L1329
-- source:
--   https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/TriangularHT.lean#L1327-L1329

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
open Auto
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [Fintype n]

theorem Auto.add_smul_one_sub_posSemidef {P : Matrix n n ℂ} (hP : P.PosSemidef) (η : ℝ) :
    (P + (η : ℂ) • (1 : Matrix n n ℂ) - (η : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by sorry
