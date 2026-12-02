-- Prove2me | Theorems.hex_71.hex_e5.Thm_UnitaryProducts_PaperProof_commuting_endpoint_transfer
-- name    : UnitaryProducts.PaperProof.commuting_endpoint_transfer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:39.424353+00:00
-- url     : https://prove2.me/theorems/71e56b97-c875-57cf-8a8b-4b65e6fe494e
-- title:
--   Paper Proof: commuting endpoint transfer
-- statement:
--   Section 5: Proposition 2.4 removes the endpoint half-step phases when the
--   orthogonal endpoint projectors commute with the Hamiltonian.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean#L23-L34
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean#L23-L34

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

theorem UnitaryProducts.PaperProof.commuting_endpoint_transfer (H : ℝ → 𝕄) (T : ℕ) (U P Q : 𝕄)
    (hH0 : (H 0).IsHermitian) (hH1 : (H 1).IsHermitian)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPc : Commute P (H 0)) (hQc : Commute Q (H 1)) :
    |‖(1 - Q) * (unitProduct H T).1 * P‖ - ‖(1 - Q) * U * P‖| ≤
      ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U‖ := by sorry
