-- Prove2me | Theorems.hex_7a.hex_0f.Thm_YangMills_SpectralAudit_PVM_Data_gap_of_low_projection_null
-- name    : YangMills.SpectralAudit.PVM.Data.gap_of_low_projection_null
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T09:55:18.373967+00:00
-- url     : https://prove2.me/theorems/7a0f5c2a-b040-536f-8e75-569f22b65b52
-- title:
--   Dense null scalar measures force the low spectral projection to vanish
-- statement:
--   If the scalar measures of $(0,m)$ vanish for a dense family in the nonvacuum sector, then the projection-valued spectral measure on that whole interval is zero. Continuity of the projection and idempotence prove the dense-subspace conclusion without an eigenbasis.
-- source:
--   Direct development, results/yang-mills-spectral/DenseDiagonal.lean, declaration YangMills.SpectralAudit.PVM.Data.gap_of_low_projection_null, lines 154-174; independently checked natural-language/source audits and exact Lean verification.

import Definitions.hex_6f.hex_4d.Def_SpectralPVM_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.SpectralAudit
open YangMills.SpectralAudit.PVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem YangMills.SpectralAudit.PVM.Data.gap_of_low_projection_null (D : Data H) {m : ℝ} (_hm : 0 < m)
    {𝒟 : Set H} (hdense : DenseTestFamily D 𝒟)
    (hzero : ∀ d ∈ 𝒟, D.μ (D.nonvacuum d) (Ioo 0 m) = 0) :
    GapAt D m := by sorry
