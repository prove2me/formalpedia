-- Prove2me | Theorems.hex_7b.hex_3e.Thm_UnitaryProducts_PaperProof_crossing_comparison_bound
-- name    : UnitaryProducts.PaperProof.crossing_comparison_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:41.893413+00:00
-- url     : https://prove2.me/theorems/7b3e0771-5721-5ac6-bdd8-be99787f7a37
-- title:
--   Paper Proof: crossing comparison bound
-- statement:
--   The crossing proof: the endpoint transfer and the explicit `1/T`
--   comparison from (4.6), with a coefficient independent of the step count.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean#L38-L77
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/Crossings.lean#L38-L77

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_b2.hex_62.Def_UnitaryProducts_PaperProof_Crossings
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Set Real Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.crossing_comparison_bound [NeZero d] {T : ℕ} (hT : 0 < T)
    (H Hd U P : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L w : ℝ} (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ L * |t - s|) (hw : w < 2 * π)
    (hwidth : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
      |(hH _ (walkCubic_sample hj)).eigenvalues p -
        (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ w)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, IsStarProjection (P s))
    (hPc : ∀ s ∈ Icc (0 : ℝ) 1, Commute (P s) (H s)) :
    let V := evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2))
    let c₀ := cellConstant w
    let c₁ := c₀ / 4 + 1 / 64
    ‖(1 - P 1) * (unitProduct H T).1 * P 0‖ ≤
      ‖(1 - P 1) * U T * P 0‖ + ‖V - U T‖ ∧
    ‖V - U T‖ ≤ (1 / T : ℝ) * (c₀ * (‖Hd 0‖ + ‖Hd 1‖) +
      (1 / 24 + frameMult w) * L + (c₁ + 2 * deriv frameMult w) * unitSupNorm Hd ^ 2) := by sorry
