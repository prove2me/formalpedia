-- Prove2me | Theorems.hex_57.hex_4c.Thm_UnitaryProducts_Paper_sum_piece_sub
-- name    : UnitaryProducts.Paper.sum_piece_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:12:08.599063+00:00
-- url     : https://prove2.me/theorems/574ca7a1-4906-528b-84b5-c1db9e9ef579
-- title:
--   Paper: sum piece sub
-- statement:
--   The finite telescope in Theorem 2.2: neighboring endpoint values leave the jumps.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean#L46-L51
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean#L46-L51

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Paper

theorem UnitaryProducts.Paper.sum_piece_sub {E : Type*} [AddCommGroup E] (l r : ℕ → E) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (r j - l j) =
      r m - l 0 - ∑ j ∈ Finset.range m, (l (j + 1) - r j) := by sorry
