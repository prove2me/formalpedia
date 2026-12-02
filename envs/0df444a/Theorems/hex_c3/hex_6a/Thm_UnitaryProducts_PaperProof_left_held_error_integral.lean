-- Prove2me | Theorems.hex_c3.hex_6a.Thm_UnitaryProducts_PaperProof_left_held_error_integral
-- name    : UnitaryProducts.PaperProof.left_held_error_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:37.125744+00:00
-- url     : https://prove2.me/theorems/c36a418b-2762-5d25-8331-8d620103731f
-- title:
--   Paper Proof: left held error integral
-- statement:
--   Section 1: integrating the raw left-held generator error over runtime `T`
--   gives a bound independent of `T`, exactly the Duhamel scaling in the prose.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LeftHeld.lean#L49-L76
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LeftHeld.lean#L49-L76

module
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_36.hex_ba.Def_UnitaryProducts_PaperProof_LeftHeld
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set Real MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.left_held_error_integral {H Hd : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    {D : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ D) :
    ∫ t in (0 : ℝ)..T, ‖H (t / T) - H ((⌊t⌋ : ℝ) / T)‖ ≤ D := by sorry
