-- Prove2me | Theorems.hex_87.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_abs_sub_le_b8dd13c6bf07
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_abs_sub_le_b8dd13c6bf07
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:05:55.408277+00:00
-- url     : https://prove2.me/theorems/87be83b6-b000-40f7-92ec-a3b63ade1be7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison abs sub le b8dd13c6bf07: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison abs sub le b8dd13c6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison abs sub le b8dd13c6bf07 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison abs sub le b8dd13c6bf07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockRealGramComparison.lean#L126-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockRealGramComparison.lean#L126-L276

import Mathlib
import Definitions.hex_06.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockRealGramComparison
import Definitions.hex_d9.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionSup
import Definitions.hex_80.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundBlock
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_85.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockRealGramComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockRealGramComparison
open MvPolynomial MeasureTheory Filter Asymptotics Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped ComplexOrder ComplexConjugate Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_abs_sub_le_b8dd13c6bf07 (hR : BlockResolutionSupBound.Statement) (d : HSMBlockDatum D K ι Ω) :
    ∃ Kc : ℝ, 1 ≤ Kc ∧ ∀ n : ℕ, 1 ≤ n →
      |blockChi d n - blockCChi d n| ≤
        (finrank ℤ (secM d.y (blockDeg d.k₀ n)) : ℝ) * (Real.log 2 + Real.log Kc + D * Real.log n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockRealGramComparison».«abs_sub_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_abs_sub_le_b8dd13c6bf07
