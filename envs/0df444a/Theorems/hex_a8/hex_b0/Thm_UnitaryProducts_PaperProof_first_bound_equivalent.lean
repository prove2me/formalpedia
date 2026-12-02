-- Prove2me | Theorems.hex_a8.hex_b0.Thm_UnitaryProducts_PaperProof_first_bound_equivalent
-- name    : UnitaryProducts.PaperProof.first_bound_equivalent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:38:46.184843+00:00
-- url     : https://prove2.me/theorems/a8b0877a-038d-5e86-a2bb-180b4cdffa0f
-- title:
--   Paper Proof: first bound equivalent
-- statement:
--   The endpoint contribution from Lemma A.3(i) has fourth-order growth as
--   `w = 2π - θ` approaches `2π` from below: `2 N′(w) κ(w)² ∼ 4π / θ⁴`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ProductCoefficients.lean#L39-L57
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ProductCoefficients.lean#L39-L57

module
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Definitions.hex_b9.hex_35.Def_UnitaryProducts_PaperProof_ProductCoefficients
set_option autoImplicit true
@[expose] public section
public section
open Real Filter
open scoped Topology
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.first_bound_equivalent :
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun θ ↦ 2 * frameLip (2 * π - θ) * walkLogSlope (2 * π - θ) ^ 2)
      (fun θ ↦ 4 * π / θ ^ 4) := by sorry
