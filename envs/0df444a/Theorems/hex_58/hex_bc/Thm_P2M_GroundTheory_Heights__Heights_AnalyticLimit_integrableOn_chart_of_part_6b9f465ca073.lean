-- Prove2me | Theorems.hex_58.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_integrableOn_chart_of_part_6b9f465ca073
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_integrableOn_chart_of_part_6b9f465ca073
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:16:52.254206+00:00
-- url     : https://prove2.me/theorems/58bc5754-070f-56aa-88ba-767eea2595f2
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit integrable On chart of part 6b9f465ca073: P2 M Ground Theory Heights  Heights Analytic Limit integrable On chart of part 6b9f465ca073
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit integrable On chart of part 6b9f465ca073 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit integrable On chart of part 6b9f465ca073 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/ConvergenceRate.lean#L83-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/ConvergenceRate.lean#L83-L109

import Mathlib
import Definitions.hex_f1.hex_f5.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Measure
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_5f.hex_1f.Thm_ReciprocityTheory_AnForm_M_integral_chartPartMeasure
import Theorems.hex_ce.hex_42.Thm_ReciprocityTheory_AnForm_M_isFiniteMeasure_chartPartMeasure
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable ChartPartition integralWith
  locDens chartPartMeasure integral_chartPartMeasure isFiniteMeasure_chartPartMeasure existsPartition
  locDensCont mIntegrableCont)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X]
omit [CompactSpace X] [T2Space X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_integrableOn_chart_of_part_6b9f465ca073 (A : FinHolAtlas D X) (P : ChartPartition A)
    (Φ : Fin D → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (s : ℝ) (j : Fin A.n) (g : X → ℝ)
    (hg : Measurable g) (hi : Integrable g (chartPartMeasure A P Φ s j)) :
    IntegrableOn (fun y => g ((A.chart j).symm y) *
      max (s * (P.χ j ((A.chart j).symm y) * locDens A Φ j y)) 0) (A.chart j).target := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«integrableOn_chart_of_part» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_integrableOn_chart_of_part_6b9f465ca073
