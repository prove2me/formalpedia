-- Prove2me | Theorems.hex_ad.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_exists_of_lift_0b7b59024329
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_exists_of_lift_0b7b59024329
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:21:18.073164+00:00
-- url     : https://prove2.me/theorems/ad6ca10c-89e1-4f06-ada2-0e2573da3ae1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge exists of lift 0b7b59024329: P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge exists of lift 0b7b59024329
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge exists of lift 0b7b59024329 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Component Res Bridge exists of lift 0b7b59024329 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSum.lean#L78-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComponentResFibreSum.lean#L78-L109

import Mathlib
import Definitions.hex_ea.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResFibreSumSheet
import Definitions.hex_4f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartImageNull
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_8d.hex_75.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeC
import Definitions.hex_a7.hex_68.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_MemConePtsIffChartIdeal
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_87.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResFibreSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ComponentResBridge
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (Res logH)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {W : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {e : ℕ}
  (R : Res ι W e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))
set_option linter.unusedSectionVars false

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_exists_of_lift_0b7b59024329 {P : Ideal (MRing ι)} {y : Fin e → ℂ} {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts P) (hzW : z ∈ zeroLocus ℂ W) (hzD : z ∉ ReciprocityTheory.AnForm.R.conePts R.D)
    (hΨz : Ψ (segre z) = Fin.cons 1 y) :
    ∃ x, R.pt x ∉ ReciprocityTheory.AnForm.R.conePts R.D ∧ Ψ (segre (R.pt x)) 0 ≠ 0 ∧
      resProj R Ψ x = y ∧ resW R Ψ x = segre z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ComponentResBridge».«exists_of_lift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResBridge_exists_of_lift_0b7b59024329
