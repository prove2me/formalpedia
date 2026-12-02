-- Prove2me | Theorems.hex_69.hex_d6.Thm_UnitaryProducts_PaperProof_affine_hamiltonian_cell_bound
-- name    : UnitaryProducts.PaperProof.affine_hamiltonian_cell_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:42.074326+00:00
-- url     : https://prove2.me/theorems/69d624ca-542f-56de-91dc-8cfeefc1950f
-- title:
--   Paper Proof: affine hamiltonian cell bound
-- statement:
--   One affine cell in the affine jump bound in Theorem 4.4: the mean-slope endpoint errors and
--   the self-curve middle term give the coefficient `N(w)*h + eta*L²`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L263-L311
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L263-L311

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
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

theorem UnitaryProducts.PaperProof.affine_hamiltonian_cell_bound [NeZero d] {H Hd : ℝ → 𝕄}
    (hH : ∀ s ∈ J, (H s).IsHermitian)
    (hd : ∀ s ∈ J, HasDerivWithinAt H (Hd s) J s)
    {L h w η : ℝ} (hbd : ∀ s ∈ J, ‖Hd s‖ ≤ L)
    (hlip : ∀ s ∈ J, ∀ t ∈ J, ‖Hd t - Hd s‖ ≤ h * |t - s|)
    (hw0 : 0 ≤ w) (hw : w < 2 * π) (hη : 0 ≤ η)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a < b)
    (hAw : ∀ p q, |(hH a ha).eigenvalues p - (hH a ha).eigenvalues q| ≤ w)
    (hBw : ∀ p q, |(hH b hb).eigenvalues p - (hH b hb).eigenvalues q| ≤ w)
    (hpoint : ∀ s ∈ J,
      ‖derivWithin (fun t ↦ frameOp (jumpSegment (H a) (H b) t) (H b - H a)) J s‖ ≤
        η * ‖H b - H a‖ ^ 2) :
    ‖frameOp (H b) (Hd b) - frameOp (H a) (Hd a)‖ ≤
      (frameBound w * h + η * L ^ 2) * (b - a) := by sorry
