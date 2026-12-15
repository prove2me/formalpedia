-- Prove2me | Theorems.hex_9b.hex_ee.Thm_YangMills_SpectralAudit_PVM_dense_diagonal_gap_iff
-- name    : YangMills.SpectralAudit.PVM.dense_diagonal_gap_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T09:58:12.771171+00:00
-- url     : https://prove2.me/theorems/9beee835-a1c3-5a98-9705-be8f5fbd06fe
-- title:
--   Dense diagonal spectral-gap equivalence
-- statement:
--   Over a genuine normalized PVM with scalar spectral measures and the semigroup/Laplace identity, absence of spectrum in $(0,m)$ is equivalent to a common decay rate on dense diagonal nonvacuum correlations. The equivalence includes both the direct bound and the dense reverse argument.
-- source:
--   Direct development, results/yang-mills-spectral/DenseDiagonal.lean, declaration YangMills.SpectralAudit.PVM.dense_diagonal_gap_iff, lines 241-252; independently checked natural-language/source audits and exact Lean verification.

import Definitions.hex_6f.hex_4d.Def_SpectralPVM_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.SpectralAudit
open YangMills.SpectralAudit.PVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem YangMills.SpectralAudit.PVM.dense_diagonal_gap_iff (D : Data H) {m : ℝ} (hm : 0 < m)
    {𝒟 : Set H} (hdense : DenseTestFamily D 𝒟) :
    GapAt D m ↔ ∀ d ∈ 𝒟, ∃ C : ℝ, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
      ∀ k, D.cor (D.nonvacuum d) (s k) ≤ C * Real.exp (-m * s k) := by sorry
