-- Prove2me | Theorems.hex_d4.hex_43.Thm_UnitaryProducts_PaperProof_left_held_generator_error
-- name    : UnitaryProducts.PaperProof.left_held_generator_error
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:28.194165+00:00
-- url     : https://prove2.me/theorems/d443ca9a-28de-584f-b126-58aaf91488b7
-- title:
--   Paper Proof: left held generator error
-- statement:
--   Section 1: the actual left-endpoint held generator of the raw sampled
--   product differs from the continuous generator by at most `D/T`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LeftHeld.lean#L24-L45
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LeftHeld.lean#L24-L45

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

theorem UnitaryProducts.PaperProof.left_held_generator_error {H Hd : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    {D : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖H (t / T) - H ((⌊t⌋ : ℝ) / T)‖ ≤ D / T := by sorry
