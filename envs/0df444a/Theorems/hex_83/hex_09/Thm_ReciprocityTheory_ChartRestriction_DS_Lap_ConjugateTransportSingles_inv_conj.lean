-- Prove2me | Theorems.hex_83.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ConjugateTransportSingles_inv_conj
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.ConjugateTransportSingles.inv_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:41:22.183784+00:00
-- url     : https://prove2.me/theorems/83094d6c-337a-5a91-8641-390f34ea4cad
-- title:
--   Conjugate Transport Singles: inv conj
-- statement:
--   The Conjugate Transport Singles construction uses the inv conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMF.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMF.lean#L18-L19

import Definitions.hex_33.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPA
import Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
import Definitions.hex_1e.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_MemLpOfBound
import Definitions.hex_5c.hex_c0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMF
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.ConjugateTransportSingles
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.ConjugateTransportSingles.inv_conj (P G : Mat k r) (hP : IsUnit P.det) : (P * G * P⁻¹)⁻¹ = P * G⁻¹ * P⁻¹ := by sorry
