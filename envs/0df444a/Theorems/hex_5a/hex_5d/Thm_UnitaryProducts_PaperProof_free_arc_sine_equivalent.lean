-- Prove2me | Theorems.hex_5a.hex_5d.Thm_UnitaryProducts_PaperProof_free_arc_sine_equivalent
-- name    : UnitaryProducts.PaperProof.free_arc_sine_equivalent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:36.802352+00:00
-- url     : https://prove2.me/theorems/5a5d8577-1260-520c-ada3-4ab20c87e144
-- title:
--   Paper Proof: free arc sine equivalent
-- statement:
--   Appendix B: the reflected sine equals
--   `sin (θ/2)`, which is asymptotic to `θ/2` as the empty arc shrinks.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean#L24-L33
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean#L24-L33

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.free_arc_sine_equivalent :
    (∀ θ : ℝ, Real.sin ((2 * π - θ) / 2) = Real.sin (θ / 2)) ∧
    Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun θ : ℝ ↦ Real.sin (θ / 2)) (fun θ ↦ θ / 2) := by sorry
