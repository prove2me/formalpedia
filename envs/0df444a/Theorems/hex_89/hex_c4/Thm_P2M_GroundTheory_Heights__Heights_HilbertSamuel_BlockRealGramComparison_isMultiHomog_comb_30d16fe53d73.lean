-- Prove2me | Theorems.hex_89.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_isMultiHomog_comb_30d16fe53d73
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_isMultiHomog_comb_30d16fe53d73
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:05:49.374473+00:00
-- url     : https://prove2.me/theorems/89c4b77a-1d2c-450b-9289-8c035c196143
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison is Multi Homog comb 30d16fe53d73: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison is Multi H
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison is Multi Homog comb 30d16fe53d73 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison is Multi Homog comb 30d16fe53d73 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockRealGramComparison.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockRealGramComparison.lean#L99-L105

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_isMultiHomog_comb_30d16fe53d73 {r : ℕ} (f : Fin r → MRing ι) (a : Fin r → ℂ) {e : K → ℕ}
    (hf : ∀ k, IsMultiHomog (f k) e) :
    IsMultiHomog (∑ k, a k • map (Int.castRingHom ℂ) (f k) : MRingOver ℂ ι) e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockRealGramComparison».«isMultiHomog_comb» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_isMultiHomog_comb_30d16fe53d73
