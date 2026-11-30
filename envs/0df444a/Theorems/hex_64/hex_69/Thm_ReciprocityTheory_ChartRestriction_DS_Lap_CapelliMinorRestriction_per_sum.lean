-- Prove2me | Theorems.hex_64.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_per_sum
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction.per_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:31:56.739153+00:00
-- url     : https://prove2.me/theorems/64694b70-8905-51be-be73-bd49277cb9f5
-- title:
--   Capelli Minor Restriction: per sum
-- statement:
--   The Capelli Minor Restriction construction uses the per sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalPA.lean#L195-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalPA.lean#L195-L203

import Definitions.hex_4b.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HaarRightStatement
import Definitions.hex_be.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HasDerivAtExp
import Definitions.hex_31.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TMapSpec
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
import Definitions.hex_33.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPA
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
variable {k r : ℕ}
variable {Vp : Type*} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction.per_sum (P : Mat k r) (μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)) (ψ : Mat k r → ℂ)
    (π : Mat k r → (Vp →L[ℂ] Vp)) {ι : Type*} (s : Finset ι) (F : ι → Mat k r → ℂ) (ξ : Vp) (x : Mat k r)
    (hF : ∀ i ∈ s, Integrable (perI P ψ π (F i) ξ x) (μW.prod μN)) :
    per P μW μN ψ π (fun G => ∑ i ∈ s, F i G) ξ x = ∑ i ∈ s, per P μW μN ψ π (F i) ξ x := by sorry
