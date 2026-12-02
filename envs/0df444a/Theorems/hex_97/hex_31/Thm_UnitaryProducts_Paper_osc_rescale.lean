-- Prove2me | Theorems.hex_97.hex_31.Thm_UnitaryProducts_Paper_osc_rescale
-- name    : UnitaryProducts.Paper.osc_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:25.819584+00:00
-- url     : https://prove2.me/theorems/97314735-4b43-5d77-8ce1-8dc18ddec6fe
-- title:
--   Paper: osc rescale
-- statement:
--   Supports the auxiliary integrated midpoint estimate: the substitution $t=Ts$ in its
--   oscillation term.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L93-L102
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean#L93-L102

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.osc_rescale (H : ℝ → 𝕄) {T : ℝ} (hT : 0 < T) (n : ℕ) (s : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, ∫ x in T * s j..T * s (j + 1),
        ‖H (x / T) - H ((T * s j + T * s (j + 1)) / 2 / T)‖ =
      T * ∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1), ‖H x - H ((s j + s (j + 1)) / 2)‖ := by sorry
