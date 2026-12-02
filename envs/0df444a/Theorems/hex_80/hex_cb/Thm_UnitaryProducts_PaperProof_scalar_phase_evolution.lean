-- Prove2me | Theorems.hex_80.hex_cb.Thm_UnitaryProducts_PaperProof_scalar_phase_evolution
-- name    : UnitaryProducts.PaperProof.scalar_phase_evolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:24.984657+00:00
-- url     : https://prove2.me/theorems/80cbea36-c488-5410-aa30-08691a9458d3
-- title:
--   Paper Proof: scalar phase evolution
-- statement:
--   Subtracting a scalar derivative from a generator multiplies its evolution by
--   the integrated scalar phase. Countably many exceptions include the endpoints.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L293-L317
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L293-L317

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.scalar_phase_evolution {a b : ℝ} {H U : ℝ → 𝕄} {φ f : ℝ → ℝ}
    (hU : IsEvolution H U a b) (hφc : ContinuousOn φ (Icc a b)) (hφa : φ a = 0)
    (E : Set ℝ) (hE : E.Countable)
    (hφd : ∀ t ∈ Ioo a b, t ∉ E → HasDerivAt φ (f t) t) :
    IsEvolution (fun t ↦ H t - (f t : ℂ) • (1 : 𝕄))
      (fun t ↦ Complex.exp ((φ t : ℂ) * I) • U t) a b := by sorry
