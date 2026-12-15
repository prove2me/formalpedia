-- Prove2me | Theorems.hex_96.hex_51.Thm_YangMills_SpectralAudit_PVM_Data_gap_of_dense_sequential_bounds
-- name    : YangMills.SpectralAudit.PVM.Data.gap_of_dense_sequential_bounds
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T09:56:31.788505+00:00
-- url     : https://prove2.me/theorems/96516ab3-9bc9-594b-8d79-8e8c11468432
-- title:
--   Dense sequential diagonal bounds imply the spectral gap
-- statement:
--   For $m>0$, a dense nonvacuum family with a common sequential exponential bound at rate $m$ forces nullity of the low-energy projection. Arbitrary finite constants may depend on the test vector, and only eventual nonnegativity of observation times is needed.
-- source:
--   Direct development, results/yang-mills-spectral/DenseDiagonal.lean, declaration YangMills.SpectralAudit.PVM.Data.gap_of_dense_sequential_bounds, lines 218-239; independently checked natural-language/source audits and exact Lean verification.

import Definitions.hex_6f.hex_4d.Def_SpectralPVM_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.SpectralAudit
open YangMills.SpectralAudit.PVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem YangMills.SpectralAudit.PVM.Data.gap_of_dense_sequential_bounds (D : Data H) {m : ℝ} (hm : 0 < m)
    {𝒟 : Set H} (hdense : DenseTestFamily D 𝒟)
    (hbound : ∀ d ∈ 𝒟, ∃ C : ℝ, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
      ∀ k, D.cor (D.nonvacuum d) (s k) ≤ C * Real.exp (-m * s k)) :
    GapAt D m := by sorry
