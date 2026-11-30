-- Prove2me | Theorems.hex_7c.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_QuotA_eqOn_unitary_of_toL2_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.QuotA.eqOn_unitary_of_toL2_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:31:27.688693+00:00
-- url     : https://prove2.me/theorems/7c5831b4-5507-5282-a8d4-b1b5f1e943dc
-- title:
--   Quot A: eq On unitary of to L2 eq
-- statement:
--   The Quot A construction uses the eq On unitary of to L2 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/ToL2CongrOnUnitaryBis.lean#L158-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/ToL2CongrOnUnitaryBis.lean#L158-L170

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
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.QuotA.eqOn_unitary_of_toL2_eq {F G : Matrix (Fin n) (Fin n) ℂ → ℂ} (hF : IsSmoothL2 ε F) (hG : IsSmoothL2 ε G)
    (h : toL2 ε F = toL2 ε G) : ∀ g ∈ UJset ε, F g = G g := by sorry
