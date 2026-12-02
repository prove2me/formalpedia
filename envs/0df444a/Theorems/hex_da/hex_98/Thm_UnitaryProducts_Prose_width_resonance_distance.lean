-- Prove2me | Theorems.hex_da.hex_98.Thm_UnitaryProducts_Prose_width_resonance_distance
-- name    : UnitaryProducts.Prose.width_resonance_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:33:33.711968+00:00
-- url     : https://prove2.me/theorems/da988b78-612b-5c4e-84cf-c85d4a0a317b
-- title:
--   Prose: width resonance distance
-- statement:
--   Section 1: a width bound leaves a uniform positive distance from every
--   nonzero multiple of `2π`, including both signs of the multiple.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L99-L109
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L99-L109

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_01.hex_cb.Def_UnitaryProducts_Prose_Fidelity
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.width_resonance_distance {x w : ℝ} (hw : w < 2 * π) (hx : |x| ≤ w)
    {m : ℤ} (hm : m ≠ 0) :
    0 < 2 * π - w ∧ 2 * π - w ≤ |x - 2 * π * m| := by sorry
