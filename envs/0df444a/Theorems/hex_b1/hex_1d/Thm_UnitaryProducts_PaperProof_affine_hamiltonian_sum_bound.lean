-- Prove2me | Theorems.hex_b1.hex_1d.Thm_UnitaryProducts_PaperProof_affine_hamiltonian_sum_bound
-- name    : UnitaryProducts.PaperProof.affine_hamiltonian_sum_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:47.245845+00:00
-- url     : https://prove2.me/theorems/b11dc4cf-7105-574d-b39e-99e658c10e91
-- title:
--   Paper Proof: affine hamiltonian sum bound
-- statement:
--   Summation of the affine-cell bounds over the sampling mesh. Multiplying
--   by `1/T` gives the paper's sum of actual correction jumps.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L317-L355
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L317-L355

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000

theorem UnitaryProducts.PaperProof.affine_hamiltonian_sum_bound [NeZero d] {T : ℕ} (hT : 0 < T)
    (H Hd : ℝ → 𝕄) (hH : ∀ s ∈ J, (H s).IsHermitian)
    (hd : ∀ s ∈ J, HasDerivWithinAt H (Hd s) J s)
    {L h w η : ℝ} (hbd : ∀ s ∈ J, ‖Hd s‖ ≤ L)
    (hlip : ∀ s ∈ J, ∀ t ∈ J, ‖Hd t - Hd s‖ ≤ h * |t - s|)
    (hw0 : 0 ≤ w) (hw : w < 2 * π) (hη : 0 ≤ η)
    (hwidth : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
      |(hH _ (walkCubic_sample hj)).eigenvalues p -
        (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ w)
    (hpoint : ∀ j < T, ∀ s ∈ J,
      ‖derivWithin (fun t ↦ frameOp
        (jumpSegment (H ((j : ℝ) / T)) (H (((j : ℝ) + 1) / T)) t)
        (H (((j : ℝ) + 1) / T) - H ((j : ℝ) / T))) J s‖ ≤
      η * ‖H (((j : ℝ) + 1) / T) - H ((j : ℝ) / T)‖ ^ 2) :
    (∑ j ∈ Finset.range T,
      ‖frameOp (H (((j : ℝ) + 1) / T)) (Hd (((j : ℝ) + 1) / T)) -
        frameOp (H ((j : ℝ) / T)) (Hd ((j : ℝ) / T))‖) ≤
      frameBound w * h + η * L ^ 2 := by sorry
