-- Prove2me | Theorems.hex_56.hex_28.Thm_UnitaryProducts_PaperProof_primitive_cell_bound
-- name    : UnitaryProducts.PaperProof.primitive_cell_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:15.679618+00:00
-- url     : https://prove2.me/theorems/56280a18-8250-5d91-840a-d8b381882e8f
-- title:
--   Paper Proof: primitive cell bound
-- statement:
--   The integrated generator difference over a complete integer cell has
--   second-order size, by the already proved trapezoidal quadrature estimate.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L69-L99
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L69-L99

module
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.primitive_cell_bound {H Hd : ℝ → 𝕄} {T j : ℕ} (hT : 0 < T) (hj : j < T)
    {D L : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ D)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ L * |t - s|) :
    ‖∫ t in (j : ℝ)..(j + 1 : ℝ), H (t / T) - H ((⌊t + 1 / 2⌋ : ℝ) / T)‖ ≤
      3 * L / (4 * (T : ℝ) ^ 2) := by sorry
