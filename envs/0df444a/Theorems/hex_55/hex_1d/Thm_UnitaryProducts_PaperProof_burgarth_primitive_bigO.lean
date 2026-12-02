-- Prove2me | Theorems.hex_55.hex_1d.Thm_UnitaryProducts_PaperProof_burgarth_primitive_bigO
-- name    : UnitaryProducts.PaperProof.burgarth_primitive_bigO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:31:30.42248+00:00
-- url     : https://prove2.me/theorems/551d6f89-e0c0-5a71-8025-e4634cbe29ad
-- title:
--   Paper Proof: burgarth primitive big O
-- statement:
--   Any choice of a time in the physical interval has the same inverse-runtime
--   bound; its implied constant is independent of that choice of times.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L186-L198
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean#L186-L198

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

theorem UnitaryProducts.PaperProof.burgarth_primitive_bigO {H Hd : ℝ → 𝕄} {L : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ L * |t - s|)
    (τ : ℕ → ℝ) (hτ : ∀ T : ℕ, 0 < T → τ T ∈ Icc (0 : ℝ) T) :
    (fun T : ℕ ↦ ∫ u in (0 : ℝ)..τ T,
      H (u / T) - H ((⌊u + 1 / 2⌋ : ℝ) / T)) =O[atTop]
      (fun T : ℕ ↦ (1 : ℝ) / T) := by sorry
