-- Prove2me | Theorems.hex_4a.hex_8b.Thm_UnitaryProducts_PaperProof_walk_band_family_iff
-- name    : UnitaryProducts.PaperProof.walk_band_family_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:52.263236+00:00
-- url     : https://prove2.me/theorems/4a8be934-cff5-5d44-a201-8a5fb4b27ea3
-- title:
--   Paper Proof: walk band family iff
-- statement:
--   On arcs shorter than one turn, the moving-band predicate is precisely the
--   family-band predicate of Definition 2.5. Unitarity places all complementary
--   spectral points on that same turn, and excluded endpoints make both arcs open.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandGap.lean#L125-L171
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandGap.lean#L125-L171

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

theorem UnitaryProducts.PaperProof.walk_band_family_iff (W : ℝ → 𝕄) (α β : ℝ → ℝ)
    (hu : (walk W 1).1)
    (horder : ∀ s ∈ Icc (0 : ℝ) 1, α s < β s ∧ β s < α s + 2 * π) :
    circularBand W α β ↔ spectralWindowFamily true W α β := by sorry
