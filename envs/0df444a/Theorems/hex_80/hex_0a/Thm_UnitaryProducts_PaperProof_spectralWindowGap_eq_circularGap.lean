-- Prove2me | Theorems.hex_80.hex_0a.Thm_UnitaryProducts_PaperProof_spectralWindowGap_eq_circularGap
-- name    : UnitaryProducts.PaperProof.spectralWindowGap_eq_circularGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:52.31834+00:00
-- url     : https://prove2.me/theorems/800a036a-24a1-5fdb-a52e-21013efc0ab1
-- title:
--   Paper Proof: spectral Window Gap eq circular Gap
-- statement:
--   Definition 2.5(ii) agrees exactly with the circular gap in one-turn coordinates.
--   Every complementary spectral phase has a representative between `β` and `α+2π`;
--   the two circular distances are then the minimum of the forward and wrapped lengths.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandGap.lean#L48-L91
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandGap.lean#L48-L91

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set
open UnitaryProducts UnitaryProducts.Paper
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.spectralWindowGap_eq_circularGap {U : 𝕄} {α β : ℝ}
    (hU : star U * U = 1) (hαβ : α < β) (hβ2 : β < α + 2 * π)
    (hα : Complex.exp (-I * (α : ℂ)) ∉ spectrum ℂ U)
    (hβ : Complex.exp (-I * (β : ℂ)) ∉ spectrum ℂ U) :
    spectralWindowGap true U α β = circularGap U α β := by sorry
