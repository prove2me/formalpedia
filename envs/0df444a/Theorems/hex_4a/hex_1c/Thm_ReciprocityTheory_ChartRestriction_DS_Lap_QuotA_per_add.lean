-- Prove2me | Theorems.hex_4a.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_QuotA_per_add
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.QuotA.per_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:31:28.096871+00:00
-- url     : https://prove2.me/theorems/4a1cc36c-0a64-5cc6-a46a-a359d46ce771
-- title:
--   Quot A: per add
-- statement:
--   The Quot A construction uses the per add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/ToL2CongrOnUnitaryBis.lean#L112-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/ToL2CongrOnUnitaryBis.lean#L112-L131

import Definitions.hex_e2.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ImageLeClosGen
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
import Definitions.hex_c0.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ToL2CongrOnUnitaryBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
open ReciprocityTheory.ChartRestriction.DS
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {Vp : Type*} [NormedAddCommGroup Vp]
  [InnerProductSpace ℂ Vp] [CompleteSpace Vp]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.QuotA.per_add {u : Fin k → ℝ} {h : ℝ} {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ}
    {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp] {π : Mat k r → (Vp →L[ℂ] Vp)}
    {μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)} {P : Mat k r} (hP : Formalism.MainNotions.S.IsCayley k r ε P)
    (hB : IsBData z c u π μW μN) (hp : pOf ε = k + r) (hq : qOf ε = r + 1) (hgap : StepGap ε r h)
    {F G : Mat k r → ℂ} (hFc : ContinuousOn F (UJset ε))
    (hFb : ∃ C : ℝ, ∀ g ∈ UJset ε, ‖F g‖ ≤ C * frob g ^ (1 - aExp ε h)) (hGc : ContinuousOn G (UJset ε))
    (hGb : ∃ C : ℝ, ∀ g ∈ UJset ε, ‖G g‖ ≤ C * frob g ^ (1 - aExp ε h)) (ξ : Vp) {x : Mat k r}
    (hx : x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) :
    per P μW μN (Formalism.MainNotions.S.psiGen k r z c) π (F + G) ξ x =
      per P μW μN (Formalism.MainNotions.S.psiGen k r z c) π F ξ x + per P μW μN (Formalism.MainNotions.S.psiGen k r z c) π G ξ x := by sorry
