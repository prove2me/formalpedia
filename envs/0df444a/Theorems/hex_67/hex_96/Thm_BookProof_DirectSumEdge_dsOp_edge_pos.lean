-- Prove2me | Theorems.hex_67.hex_96.Thm_BookProof_DirectSumEdge_dsOp_edge_pos
-- name    : BookProof.DirectSumEdge.dsOp_edge_pos
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T22:58:43.009989+00:00
-- url     : https://prove2.me/theorems/6796a794-1922-40df-b7f6-3eea2cb25db5
-- title:
--   `BookProof.DirectSumEdge.dsOp_edge_pos` (H : ∀ i, D i →ₗ[ℂ] G i) {nu : ℝ} (hnu : 0 < nu) (nus : ι → ℝ) (hle : ∀ i, nu ≤ nus i) (hedge : ∀ i (u : D i), nus i * ‖(u : G i)‖...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterDirectSumEdge`.
--
--   `BookProof.DirectSumEdge.dsOp_edge_pos` (H : ∀ i, D i →ₗ[ℂ] G i) {nu : ℝ} (hnu : 0 < nu) (nus : ι → ℝ) (hle : ∀ i, nu ≤ nus i) (hedge : ∀ i (u : D i), nus i * ‖(u : G i)‖ ^ 2 ≤ quadForm (H i) u) (x : dsCore D) (hx : (x : lp G 2) ≠ 0) : 0 < quadForm (dsOp H) x
--
--   Formalization note: Lean 4 identifier `BookProof.DirectSumEdge.dsOp_edge_pos`.

-- Generated from ChapterDirectSumEdge.lean — theorem BookProof.DirectSumEdge.dsOp_edge_pos
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_49.hex_89.Def_ChapterDirectSumEdge
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.DirectSumEsa
open BookProof.DirectSumEdge



open BookProof.FarisLavine BookProof.DirectSumEsa

noncomputable section

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)] {D : ∀ i, Submodule ℂ (G i)}

theorem BookProof.DirectSumEdge.dsOp_edge_pos (H : ∀ i, D i →ₗ[ℂ] G i) {nu : ℝ} (hnu : 0 < nu) (nus : ι → ℝ)
    (hle : ∀ i, nu ≤ nus i)
    (hedge : ∀ i (u : D i), nus i * ‖(u : G i)‖ ^ 2 ≤ quadForm (H i) u) (x : dsCore D)
    (hx : (x : lp G 2) ≠ 0) :
    0 < quadForm (dsOp H) x := by sorry
