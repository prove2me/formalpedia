-- Prove2me | Theorems.hex_bc.hex_8a.Thm_UnitaryProducts_Prose_localSteps_norm_integrable
-- name    : UnitaryProducts.Prose.localSteps_norm_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:21:05.467945+00:00
-- url     : https://prove2.me/theorems/bc8aecfb-bcb2-5368-ac08-b3d26620f080
-- title:
--   Prose: local Steps norm integrable
-- statement:
--   Section 3.2: the norm integrands on checkpoint intervals are integrable.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/MidpointError.lean#L33-L40
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/MidpointError.lean#L33-L40

module
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
public import Definitions.hex_bc.hex_e4.Def_UnitaryProducts_Approximation_MidpointError
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
open UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.localSteps_norm_integrable {H : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 T) {n : ℕ} {t : ℕ → ℝ}
    (ht : (variationCheckpoints H T n).2.1 t) {j : ℕ} (hj : j < n) (c : 𝕄) :
    IntervalIntegrable (fun x ↦ ‖H x - c‖) volume (t j) (t (j + 1)) := by sorry
