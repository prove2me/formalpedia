-- Prove2me | Theorems.hex_81.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_quad_gram_4efba6510f83
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_quad_gram_4efba6510f83
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:03:52.327432+00:00
-- url     : https://prove2.me/theorems/813a8c49-7159-52e0-a319-2e4ab7e26aa0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison quad gram 4efba6510f83: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison quad gram 4efba6510f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison quad gram 4efba6510f83 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Real Gram Comparison quad gram 4efba6510f83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockRealGramComparison.lean#L62-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockRealGramComparison.lean#L62-L92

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_quad_gram_4efba6510f83 {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : HermLine ι) (n : ℕ) {r : ℕ}
    (f : Fin r → MRing ι) (p : X → (Σ k, ι k) → ℂ) (M : Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ k l, M k l = ∫ x, pairValH A n (map (Int.castRingHom ℚ) (f k)) (map (Int.castRingHom ℚ) (f l)) (p x) ∂μ)
    (hi : ∀ k l, Integrable (fun x =>
      pairValH A n (map (Int.castRingHom ℚ) (f k)) (map (Int.castRingHom ℚ) (f l)) (p x)) μ)
    (c : Fin r → ℂ) :
    star c ⬝ᵥ (M *ᵥ c) =
      ((∫ x, (‖∑ k, conj (c k) * eval (p x) (map (Int.castRingHom ℂ) (f k))‖ / A.h (p x) ^ n) ^ 2 ∂μ : ℝ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockRealGramComparison».«quad_gram» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockRealGramComparison_quad_gram_4efba6510f83
