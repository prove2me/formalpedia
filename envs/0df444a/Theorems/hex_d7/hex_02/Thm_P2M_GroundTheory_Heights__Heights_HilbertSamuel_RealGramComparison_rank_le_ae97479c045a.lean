-- Prove2me | Theorems.hex_d7.hex_02.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_rank_le_ae97479c045a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_rank_le_ae97479c045a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:05:43.785136+00:00
-- url     : https://prove2.me/theorems/d702d8ed-6901-4f7d-a659-61710cef237a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison rank le ae97479c045a: P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison rank le ae97479c045a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison rank le ae97479c045a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison rank le ae97479c045a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRealGramComparison.lean#L212-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRealGramComparison.lean#L212-L232

import Mathlib
import Definitions.hex_7c.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealGramComparison
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_74.hex_93.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_BergmanDerivSt
import Definitions.hex_e7.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRealGramComparison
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
open MvPolynomial MeasureTheory Filter Asymptotics Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder ComplexConjugate Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_rank_le_ae97479c045a (hP : ProjectionBounds.Statement) (hF : PullFSExtension.Statement) (d : HSMDatum D Ω κ)
    (e : Fin (D + 1) → Ix κ) (hfr : IsProjFrame d.x e) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, (finrank ℤ (sec ℤ d.x n) : ℝ) ≤ A * ((n : ℝ) + 1) ^ D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RealGramComparison».«rank_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_rank_le_ae97479c045a
