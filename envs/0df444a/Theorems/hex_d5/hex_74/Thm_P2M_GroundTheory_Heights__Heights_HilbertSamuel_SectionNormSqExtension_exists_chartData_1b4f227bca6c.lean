-- Prove2me | Theorems.hex_d5.hex_74.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_exists_chartData_1b4f227bca6c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_exists_chartData_1b4f227bca6c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:31:31.715309+00:00
-- url     : https://prove2.me/theorems/d5747595-7e45-5b98-9cd8-0e3eb32e2c26
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension exists chart Data 1b4f227bca6c: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension exists chart D
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension exists chart Data 1b4f227bca6c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension exists chart Data 1b4f227bca6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/ExistsFormOfMemChartRingZ.lean#L333-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/ExistsFormOfMemChartRingZ.lean#L333-L372

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_exists_chartData_1b4f227bca6c [DecidableEq K] (y : (Σ k, ι k) → Ω) (A : HermLine ι) (m N : ℕ) (v : Fin N → Ω)
    (hv : ∀ j, v j ∈ chartLat y A.a m) (c : ∀ k, ι k) :
    ∃ (d e : K → ℕ) (G : Fin N → MRing ι), (∀ k, (e k : ℤ) = d k + m * A.a k) ∧
      (∀ j, IsMultiHomog (G j) e) ∧ ∀ j, aeval y (G j) = v j * aeval y (chartMon c d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«exists_chartData» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_exists_chartData_1b4f227bca6c
