-- Prove2me | Theorems.hex_b2.hex_88.Thm_Auto_carlesonWeight_le_mass
-- name    : Auto.carlesonWeight_le_mass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T18:38:41.755963+00:00
-- url     : https://prove2.me/theorems/b2889f77-c5a7-4cd4-abd2-ec14421310ce
-- title:
--   Auto: carleson Weight le mass
-- statement:
--   The Auto construction uses the carleson Weight le mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/Carleson.lean#L122-L123
-- source:
--   https://github.com/roos-j/lean-triangular/blob/670ecd489621258be7e18ae71dbb3c43a1afec04/Triangular/Auto/Carleson.lean#L122-L123

module
public import Definitions.hex_f5.hex_87.Def_Triangular_Auto_TriangularHT
public import Definitions.hex_a3.hex_a7.Def_Triangular_Auto_Carleson
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal Convolution
noncomputable section

theorem Auto.carlesonWeight_le_mass (t : ℝ) : carlesonWeight t ≤ carlesonMass := by sorry
