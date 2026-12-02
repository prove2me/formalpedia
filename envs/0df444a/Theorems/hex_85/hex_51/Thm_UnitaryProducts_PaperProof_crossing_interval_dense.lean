-- Prove2me | Theorems.hex_85.hex_51.Thm_UnitaryProducts_PaperProof_crossing_interval_dense
-- name    : UnitaryProducts.PaperProof.crossing_interval_dense
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:39.209361+00:00
-- url     : https://prove2.me/theorems/85519b8c-13ef-594d-9217-214dede80ecb
-- title:
--   Paper Proof: crossing interval dense
-- statement:
--   Removing one point from the unit interval leaves a set dense in that
--   interval; this is the continuity step at a possibly exceptional endpoint.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean#L92-L100
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean#L92-L100

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_b2.hex_62.Def_UnitaryProducts_PaperProof_Crossings
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Set Real Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.crossing_interval_dense (s₀ : ℝ) :
    Icc (0 : ℝ) 1 ⊆ closure (Icc (0 : ℝ) 1 \ {s₀}) := by sorry
