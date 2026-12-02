-- Prove2me | Theorems.hex_cd.hex_6f.Thm_UnitaryProducts_Paper_corrector_cancels_taylor
-- name    : UnitaryProducts.Paper.corrector_cancels_taylor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:12:29.687155+00:00
-- url     : https://prove2.me/theorems/cd6f6226-aa36-529e-b163-7b827d4ccf66
-- title:
--   Paper: corrector cancels taylor
-- statement:
--   Section 1 and the abstract, within-step cancellation: substituting the corrector equation
--   removes the linear Taylor term from the comparison residual. The Taylor remainder and
--   the product of the Hamiltonian difference with the corrector remain.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicFrameDecomposition.lean#L30-L36
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PeriodicFrameDecomposition.lean#L30-L36

module
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Paper
open Complex
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.corrector_cancels_taylor (K G Y Yd D : 𝕄) (τ : ℝ)
    (heq : Yd + I • (G * Y - Y * G) = τ • D) :
    K - G - Yd - I • (K * Y - Y * G) =
      K - G - τ • D - I • ((K - G) * Y) := by sorry
